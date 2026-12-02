-- Prove2me | solution 1 for BackreferenceMatching.normalization_correct_size
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:42:54.444761+00:00
-- url     : https://prove2.me/submissions/caa25a31-5a5a-4d44-bea9-ee50ee382790

import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Mathlib.Tactic.Linarith

namespace BackreferenceMatching

variable {q : ℕ}

theorem run_alt_iff {e f : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.alt e f) ρ w σ i ↔ Run e ρ w σ i ∨ Run f ρ w σ i := by
  constructor
  · intro h
    cases h with
    | left h => exact Or.inl h
    | right h => exact Or.inr h
  · rintro (h | h)
    · exact .left h
    · exact .right h

theorem run_seq_iff {e f : Expr q} {ρ τ : Valuation q} {w : Word q} {n : ℕ} :
    Run (.seq e f) ρ w τ n ↔
      ∃ u v σ i j, Run e ρ u σ i ∧ Run f σ v τ j ∧ w = u ++ v ∧ n = i + j := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => exact ⟨_, _, _, _, _, h₁, h₂, rfl, rfl⟩
  · rintro ⟨u,v,σ,i,j,h₁,h₂,rfl,rfl⟩
    exact .seq h₁ h₂

theorem run_capture_iff {e : Expr q} {x : ℕ} {ρ τ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.capture x e) ρ w τ i ↔ ∃ σ, Run e ρ w σ i ∧ τ = Function.update σ x w := by
  constructor
  · intro h
    cases h with
    | capture _ h => exact ⟨_, h, rfl⟩
  · rintro ⟨σ,h,rfl⟩
    exact .capture _ h

/-- The control choices of a complete run may be replayed from any store.
Only the emitted word and final store may change. -/
theorem Run.replay {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (ρ' : Valuation q) : ∃ v τ, Run e ρ' v τ i := by
  induction h generalizing ρ' with
  | eps => exact ⟨_, _, .eps _⟩
  | letter => exact ⟨_, _, .letter _ _⟩
  | left _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,τ,.left hv⟩
  | right _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,τ,.right hv⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u,σ,hu⟩ := ih₁ ρ'
    obtain ⟨v,τ,hv⟩ := ih₂ σ
    exact ⟨_,τ,.seq hu hv⟩
  | starZero => exact ⟨_,_,.starZero _ _⟩
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨u,σ,hu⟩ := ih₁ ρ'
    obtain ⟨v,τ,hv⟩ := ih₂ σ
    exact ⟨_,τ,.starStep hu hv⟩
  | capture x _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,_,.capture x hv⟩
  | read => exact ⟨_,_,.read _ _⟩

/-- A star run is a finite sequence of body runs, with the store passed
from each factor to the next. -/
inductive Iter (e : Expr q) : Valuation q → Word q → Valuation q → ℕ → Prop where
  | nil (ρ : Valuation q) : Iter e ρ [] ρ 0
  | cons {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
      (head : Run e ρ u σ i) (tail : Iter e σ v τ j) : Iter e ρ (u ++ v) τ (i + j)

theorem run_star_iff {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.star e) ρ w σ i ↔ Iter e ρ w σ i := by
  constructor
  · intro h
    generalize he : Expr.star e = g at h
    induction h with
    | starZero => cases he; exact .nil _
    | starStep h₁ _ _ ih => cases he; exact .cons h₁ (ih rfl)
    | _ => cases he
  · intro h
    induction h with
    | nil => exact .starZero _ _
    | cons head _ ih => exact .starStep head ih

theorem Iter.append {e : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
    (h : Iter e ρ u σ i) (h' : Iter e σ v τ j) : Iter e ρ (u ++ v) τ (i + j) := by
  induction h with
  | nil => simpa using h'
  | cons head _ ih => simpa [List.append_assoc, Nat.add_assoc] using Iter.cons head (ih h')

theorem star_append {e : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
    (h : Run (.star e) ρ u σ i) (h' : Run (.star e) σ v τ j) :
    Run (.star e) ρ (u ++ v) τ (i + j) :=
  run_star_iff.mpr ((run_star_iff.mp h).append (run_star_iff.mp h'))

theorem mem_regex_star_cons {r : Reg q} {u v : Word q}
    (hu : u ∈ r.matches') (hv : v ∈ r.star.matches') : u ++ v ∈ r.star.matches' := by
  obtain ⟨chunks, rfl, h⟩ := Language.mem_kstar.mp hv
  exact Language.mem_kstar.mpr ⟨u :: chunks, rfl, by simpa using And.intro hu h⟩

theorem Run.zero_mem {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (hi : i = 0) : w ∈ (zeroRegex e).matches' := by
  induction h with
  | eps => rfl
  | letter => rfl
  | left _ ih => exact Or.inl (ih hi)
  | right _ ih => exact Or.inr (ih hi)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hi
    exact Language.append_mem_mul (ih₁ h₁) (ih₂ h₂)
  | starZero => exact Language.nil_mem_kstar _
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hi
    exact mem_regex_star_cons (ih₁ h₁) (ih₂ h₂)
  | capture _ _ ih => exact ih hi
  | read => contradiction

theorem run_of_zero_mem (e : Expr q) (ρ : Valuation q) {w : Word q}
    (hw : w ∈ (zeroRegex e).matches') : ∃ σ, Run e ρ w σ 0 := by
  induction e generalizing ρ w with
  | zero => exact False.elim hw
  | eps => obtain rfl : w = [] := hw; exact ⟨_, .eps _⟩
  | letter a => obtain rfl : w = [a] := hw; exact ⟨_, .letter _ _⟩
  | read => exact False.elim hw
  | alt e f ih₁ ih₂ =>
    rcases (Language.mem_add _ _ _).mp hw with h | h
    · obtain ⟨σ,hσ⟩ := ih₁ ρ h
      exact ⟨σ,.left hσ⟩
    · obtain ⟨σ,hσ⟩ := ih₂ ρ h
      exact ⟨σ,.right hσ⟩
  | seq e f ih₁ ih₂ =>
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨σ,hσ⟩ := ih₁ ρ hu
    obtain ⟨τ,hτ⟩ := ih₂ σ hv
    exact ⟨τ,.seq hσ hτ⟩
  | star e ih =>
    obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hw
    clear hw
    induction chunks generalizing ρ with
    | nil => exact ⟨_,.starZero _ _⟩
    | cons u us rec =>
      obtain ⟨σ,hσ⟩ := ih ρ (hc u (.head _))
      obtain ⟨τ,hτ⟩ := rec σ (fun v hv => hc v (.tail _ hv))
      exact ⟨τ,.starStep hσ hτ⟩
  | capture x e ih =>
    obtain ⟨σ,hσ⟩ := ih ρ hw
    exact ⟨_,.capture x hσ⟩

theorem zeroRegex_correct (e : Expr q) (ρ : Valuation q) (w : Word q) :
    w ∈ (zeroRegex e).matches' ↔ ∃ σ, Run e ρ w σ 0 :=
  ⟨run_of_zero_mem e ρ, fun ⟨_,h⟩ => h.zero_mem rfl⟩

theorem zeroRegex_size (e : Expr q) : regSize (zeroRegex e) ≤ e.size := by
  induction e <;> simp_all [zeroRegex, regSize, Expr.size] <;> omega

end BackreferenceMatching

namespace BackreferenceMatching

variable {q : ℕ}

/-- A distinguished read outside a star, with zero reads before and after it. -/
inductive Single : Expr q → Valuation q → Word q → Prop where
  | read (x : ℕ) (ρ : Valuation q) : Single (.read x) ρ (ρ x)
  | left {e f : Expr q} {ρ : Valuation q} {u : Word q} (h : Single e ρ u) :
      Single (.alt e f) ρ u
  | right {e f : Expr q} {ρ : Valuation q} {u : Word q} (h : Single f ρ u) :
      Single (.alt e f) ρ u
  | seqLeft {e f : Expr q} {ρ : Valuation q} {u v : Word q}
      (h : Single e ρ u) (tail : v ∈ (zeroRegex f).matches') : Single (.seq e f) ρ (u ++ v)
  | seqRight {e f : Expr q} {ρ σ : Valuation q} {u v : Word q}
      (head : Run e ρ u σ 0) (h : Single f σ v) : Single (.seq e f) ρ (u ++ v)
  | capture (x : ℕ) {e : Expr q} {ρ : Valuation q} {u : Word q} (h : Single e ρ u) :
      Single (.capture x e) ρ u

theorem Single.toRun {e : Expr q} {ρ : Valuation q} {w : Word q}
    (h : Single e ρ w) : ∃ σ, Run e ρ w σ 1 := by
  induction h with
  | read => exact ⟨_, .read _ _⟩
  | left _ ih => obtain ⟨σ,hs⟩ := ih; exact ⟨σ,.left hs⟩
  | right _ ih => obtain ⟨σ,hs⟩ := ih; exact ⟨σ,.right hs⟩
  | seqLeft _ tail ih =>
    obtain ⟨σ,hs⟩ := ih
    obtain ⟨τ,ht⟩ := run_of_zero_mem _ σ tail
    exact ⟨τ,.seq hs ht⟩
  | seqRight head _ ih =>
    obtain ⟨τ,ht⟩ := ih
    exact ⟨τ,.seq head ht⟩
  | capture x _ ih =>
    obtain ⟨σ,hs⟩ := ih
    exact ⟨_,.capture x hs⟩

/-- A witness that the one-use condition fails, available from any initial store. -/
def HasTwoReads (e : Expr q) : Prop :=
  ∀ ρ : Valuation q, ∃ w σ i, 2 ≤ i ∧ Run e ρ w σ i

private theorem star_hasTwoReads {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run (.star e) ρ w σ i) (hi : 0 < i) : HasTwoReads (.star e) := by
  intro τ
  obtain ⟨u,τ₁,h₁⟩ := h.replay τ
  obtain ⟨v,τ₂,h₂⟩ := h.replay τ₁
  exact ⟨_,τ₂,_,by omega, star_append h₁ h₂⟩

/-- A read underneath a star can be repeated while replaying the rest of the derivation. -/
theorem Run.single_or_two {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (hi : i = 1) : Single e ρ w ∨ HasTwoReads e := by
  induction h with
  | eps | letter | starZero => contradiction
  | read => exact .inl (.read _ _)
  | left _ ih =>
    rcases ih hi with h | pump
    · exact .inl (.left h)
    · right; intro τ
      obtain ⟨v,τ',j,hj,hv⟩ := pump τ
      exact ⟨v,τ',j,hj,.left hv⟩
  | right _ ih =>
    rcases ih hi with h | pump
    · exact .inl (.right h)
    · right; intro τ
      obtain ⟨v,τ',j,hj,hv⟩ := pump τ
      exact ⟨v,τ',j,hj,.right hv⟩
  | @seq e f ρ σ τ u v i j h₁ h₂ ih₁ ih₂ =>
    by_cases ei : i = 1
    · have ej : j = 0 := by omega
      rcases ih₁ ei with h | pump
      · exact .inl (.seqLeft h (h₂.zero_mem ej))
      · right; intro ρ'
        obtain ⟨u',σ',k,hk,hu⟩ := pump ρ'
        obtain ⟨v',τ',hv⟩ := h₂.replay σ'
        exact ⟨_,τ',_,by omega,.seq hu hv⟩
    · have ei₀ : i = 0 := by omega
      have ej : j = 1 := by omega
      rcases ih₂ ej with h | pump
      · exact .inl (.seqRight (ei₀ ▸ h₁) h)
      · right; intro ρ'
        obtain ⟨u',σ',hu⟩ := h₁.replay ρ'
        obtain ⟨v',τ',k,hk,hv⟩ := pump σ'
        exact ⟨_,τ',_,by omega,.seq hu hv⟩
  | starStep h₁ h₂ _ _ =>
    exact .inr (star_hasTwoReads (.starStep h₁ h₂) (by omega))
  | capture x _ ih =>
    rcases ih hi with h | pump
    · exact .inl (.capture x h)
    · right; intro τ
      obtain ⟨v,τ',j,hj,hv⟩ := pump τ
      exact ⟨_,_,j,hj,.capture x hv⟩

theorem oneUse_iff_zero_or_single {e : Expr q} (he : BoundedUse 1 e) (w : Word q) :
    Matches e w ↔ w ∈ (zeroRegex e).matches' ∨ Single e (initial q) w := by
  constructor
  · rintro ⟨σ,i,h⟩
    have hi := he w σ i h
    by_cases h₀ : i = 0
    · exact .inl (h.zero_mem h₀)
    · rcases h.single_or_two (by omega) with hs | pump
      · exact .inr hs
      · obtain ⟨v,τ,k,hk,hv⟩ := pump (initial q)
        have := he v τ k hv
        omega
  · rintro (h | h)
    · obtain ⟨σ,hs⟩ := run_of_zero_mem e (initial q) h
      exact ⟨σ,0,hs⟩
    · obtain ⟨σ,hs⟩ := h.toRun
      exact ⟨σ,1,hs⟩

def ReadCut.accepts (p : ReadCut q) (ρ : Valuation q) (w : Word q) : Prop :=
  ∃ u σ v, Run p.before ρ u σ 0 ∧ v ∈ p.afterPart.matches' ∧ w = u ++ σ p.name ++ v

theorem readCut_prepend_iff (e : Expr q) (p : ReadCut q) (ρ : Valuation q) (w : Word q) :
    (p.prepend e).accepts ρ w ↔
      ∃ u σ v, Run e ρ u σ 0 ∧ p.accepts σ v ∧ w = u ++ v := by
  constructor
  · rintro ⟨pre,τ,post,hpre,hpost,rfl⟩
    obtain ⟨u,v,σ,i,j,h₁,h₂,rfl,hij⟩ := run_seq_iff.mp hpre
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i; subst j
    exact ⟨u,σ,_,h₁,⟨v,τ,post,h₂,hpost,rfl⟩,by simp [ReadCut.prepend,List.append_assoc]⟩
  · rintro ⟨u,σ,v,hu,⟨v',τ,post,hv,hpost,rfl⟩,rfl⟩
    exact ⟨_,τ,post,.seq hu hv,hpost,by simp [ReadCut.prepend,List.append_assoc]⟩

theorem readCut_append_iff (f : Reg q) (p : ReadCut q) (ρ : Valuation q) (w : Word q) :
    (p.append f).accepts ρ w ↔
      ∃ u v, p.accepts ρ u ∧ v ∈ f.matches' ∧ w = u ++ v := by
  constructor
  · rintro ⟨pre,σ,post,hpre,hpost,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Language.mem_mul.mp hpost
    exact ⟨_,b,⟨pre,σ,a,hpre,ha,rfl⟩,hb,by simp [ReadCut.append,List.append_assoc]⟩
  · rintro ⟨u,v,⟨pre,σ,post,hpre,hpost,rfl⟩,hv,rfl⟩
    exact ⟨pre,σ,post ++ v,hpre,Language.append_mem_mul hpost hv,by simp [ReadCut.append,List.append_assoc]⟩

theorem single_iff_readCuts (e : Expr q) (ρ : Valuation q) (w : Word q) :
    Single e ρ w ↔ ∃ p ∈ readCuts e, p.accepts ρ w := by
  constructor
  · intro h
    induction h with
    | read => exact ⟨_,List.mem_singleton_self _,[],_,[],.eps _,rfl,by simp⟩
    | left _ ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨p,List.mem_append_left _ hp,hw⟩
    | right _ ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨p,List.mem_append_right _ hp,hw⟩
    | seqLeft _ hf ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem hp),
        (readCut_append_iff _ _ _ _).mpr ⟨_,_,hw,hf,rfl⟩⟩
    | seqRight he _ ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem hp),
        (readCut_prepend_iff _ _ _ _).mpr ⟨_,_,_,he,hw,rfl⟩⟩
    | capture _ _ ih => exact ih
  · induction e generalizing ρ w with
    | zero | eps | letter | star => simp [readCuts]
    | read x =>
      rintro ⟨p,hp,u,σ,v,hu,hv,rfl⟩
      simp only [readCuts,List.mem_singleton] at hp
      subst p
      cases hu
      obtain rfl : v = [] := hv
      simpa using Single.read x ρ
    | capture x e ih =>
      intro h; exact .capture x (ih _ _ h)
    | alt e f ih₁ ih₂ =>
      rintro ⟨p,hp,hw⟩
      rcases List.mem_append.mp hp with he | hf
      · exact .left (ih₁ _ _ ⟨p,he,hw⟩)
      · exact .right (ih₂ _ _ ⟨p,hf,hw⟩)
    | seq e f ih₁ ih₂ =>
      rintro ⟨p,hp,hw⟩
      rcases List.mem_append.mp hp with he | hf
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
        obtain ⟨u,v,hu,hv,rfl⟩ := (readCut_append_iff _ _ _ _).mp hw
        exact .seqLeft (ih₁ _ _ ⟨r,hr,hu⟩) hv
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
        obtain ⟨u,σ,v,hu,hv,rfl⟩ := (readCut_prepend_iff _ _ _ _).mp hw
        exact .seqRight hu (ih₂ _ _ ⟨r,hr,hv⟩)

theorem readCuts_length (e : Expr q) : (readCuts e).length ≤ e.size := by
  induction e <;> simp_all [readCuts,Expr.size] <;> omega

theorem readCut_sizes {e : Expr q} {p : ReadCut q} (hp : p ∈ readCuts e) :
    p.before.size ≤ e.size ∧ regSize p.afterPart ≤ e.size := by
  induction e generalizing p with
  | zero | eps | letter | star => simp [readCuts] at hp
  | read x => simp only [readCuts,List.mem_singleton] at hp; subst p; simp [Expr.size,regSize]
  | capture x e ih =>
    obtain ⟨h₁,h₂⟩ := ih hp
    simp only [Expr.size]; omega
  | alt e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨h₁,h₂⟩ := ih₁ h
      simp only [Expr.size]; omega
    · obtain ⟨h₁,h₂⟩ := ih₂ h
      simp only [Expr.size]; omega
  | seq e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁,h₂⟩ := ih₁ hr
      have h₃ := zeroRegex_size f
      simp only [ReadCut.append,Expr.size,regSize]; omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁,h₂⟩ := ih₂ hr
      simp only [ReadCut.prepend,Expr.size]; omega

end BackreferenceMatching

namespace BackreferenceMatching

variable {q : ℕ}

def CaptureFrame.describes (p : CaptureFrame q) (w value : Word q) : Prop :=
  ∃ u v, u ∈ p.lead.matches' ∧ value ∈ p.saved.matches' ∧ v ∈ p.trail.matches' ∧
    w = u ++ value ++ v

theorem CaptureFrame.prepend_iff (r : Reg q) (p : CaptureFrame q) (w value : Word q) :
    (p.prepend r).describes w value ↔
      ∃ u v, u ∈ r.matches' ∧ p.describes v value ∧ w = u ++ v := by
  constructor
  · rintro ⟨a,b,ha,hv,hb,rfl⟩
    obtain ⟨u,hu,v,hm,rfl⟩ := Language.mem_mul.mp ha
    exact ⟨u,_,hu,⟨v,b,hm,hv,hb,rfl⟩,by simp [List.append_assoc]⟩
  · rintro ⟨u,v,hu,⟨a,b,ha,hv,hb,rfl⟩,rfl⟩
    exact ⟨u ++ a,b,Language.append_mem_mul hu ha,hv,hb,by simp [List.append_assoc]⟩

theorem CaptureFrame.append_iff (r : Reg q) (p : CaptureFrame q) (w value : Word q) :
    (p.append r).describes w value ↔
      ∃ u v, p.describes u value ∧ v ∈ r.matches' ∧ w = u ++ v := by
  constructor
  · rintro ⟨a,b,ha,hv,hb,rfl⟩
    obtain ⟨u,hu,v,hm,rfl⟩ := Language.mem_mul.mp hb
    exact ⟨_,v,⟨a,u,ha,hv,hu,rfl⟩,hm,by simp [List.append_assoc]⟩
  · rintro ⟨u,v,⟨a,b,ha,hv,hb,rfl⟩,hm,rfl⟩
    exact ⟨a,b ++ v,ha,hv,Language.append_mem_mul hb hm,by simp [List.append_assoc]⟩

theorem starFrame_iff (x : ℕ) (e : Expr q) (p : CaptureFrame q) (w value : Word q) :
    (starFrame x e p).describes w value ↔
      ∃ u m v, u ∈ (zeroRegex e).star.matches' ∧ p.describes m value ∧
        v ∈ (noWrite x e).star.matches' ∧ w = u ++ m ++ v := by
  constructor
  · intro h
    obtain ⟨a,v,ha,hv,rfl⟩ := (CaptureFrame.append_iff ..).mp h
    obtain ⟨u,m,hu,hm,rfl⟩ := (CaptureFrame.prepend_iff ..).mp ha
    exact ⟨u,m,v,hu,hm,hv,rfl⟩
  · rintro ⟨u,m,v,hu,hm,hv,rfl⟩
    exact (CaptureFrame.append_iff ..).mpr
      ⟨_,v,(CaptureFrame.prepend_iff ..).mpr ⟨u,m,hu,hm,rfl⟩,hv,rfl⟩

theorem run_of_noWrite (x : ℕ) (e : Expr q) (ρ : Valuation q) {w : Word q}
    (hw : w ∈ (noWrite x e).matches') : ∃ σ, Run e ρ w σ 0 ∧ σ x = ρ x := by
  induction e generalizing ρ w with
  | zero => exact False.elim hw
  | eps => obtain rfl : w = [] := hw; exact ⟨_, .eps _, rfl⟩
  | letter a => obtain rfl : w = [a] := hw; exact ⟨_, .letter _ _, rfl⟩
  | read => exact False.elim hw
  | alt e f ih₁ ih₂ =>
    rcases (Language.mem_add _ _ _).mp hw with h | h
    · obtain ⟨σ,hs,hx⟩ := ih₁ ρ h
      exact ⟨σ,.left hs,hx⟩
    · obtain ⟨σ,hs,hx⟩ := ih₂ ρ h
      exact ⟨σ,.right hs,hx⟩
  | seq e f ih₁ ih₂ =>
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨σ,hs,hx⟩ := ih₁ ρ hu
    obtain ⟨τ,ht,hy⟩ := ih₂ σ hv
    exact ⟨τ,.seq hs ht,hy.trans hx⟩
  | star e ih =>
    obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hw
    clear hw
    induction chunks generalizing ρ with
    | nil => exact ⟨_,.starZero _ _,rfl⟩
    | cons u us rec =>
      obtain ⟨σ,hs,hx⟩ := ih ρ (hc u (.head _))
      obtain ⟨τ,ht,hy⟩ := rec σ (fun v hv => hc v (.tail _ hv))
      exact ⟨τ,.starStep hs ht,hy.trans hx⟩
  | capture y e ih =>
    by_cases h : y = x
    · simp [noWrite,h,RegularExpression.matches'] at hw
    · simp only [noWrite,if_neg h] at hw
      obtain ⟨σ,hs,hx⟩ := ih ρ hw
      exact ⟨_,.capture y hs,by simpa [Function.update_of_ne (Ne.symm h)] using hx⟩

theorem run_of_lastFrame (x : ℕ) (e : Expr q) {p : CaptureFrame q} (hp : p ∈ lastFrames x e)
    {w value : Word q} (hw : p.describes w value) (ρ : Valuation q) :
    ∃ σ, Run e ρ w σ 0 ∧ σ x = value := by
  induction e generalizing p w value ρ with
  | zero | eps | letter | read => simp [lastFrames] at hp
  | alt e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨σ,hs,hx⟩ := ih₁ h hw ρ
      exact ⟨σ,.left hs,hx⟩
    · obtain ⟨σ,hs,hx⟩ := ih₂ h hw ρ
      exact ⟨σ,.right hs,hx⟩
  | seq e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨r,hrMem,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,v,hu,hv,rfl⟩ := (CaptureFrame.append_iff ..).mp hw
      obtain ⟨σ,hs,hx⟩ := ih₁ hrMem hu ρ
      obtain ⟨τ,ht,hy⟩ := run_of_noWrite x f σ hv
      exact ⟨τ,.seq hs ht,hy.trans hx⟩
    · obtain ⟨r,hrMem,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,v,hu,hv,rfl⟩ := (CaptureFrame.prepend_iff ..).mp hw
      obtain ⟨σ,hs⟩ := run_of_zero_mem e ρ hu
      obtain ⟨τ,ht,hx⟩ := ih₂ hrMem hv σ
      exact ⟨τ,.seq hs ht,hx⟩
  | star e ih =>
    obtain ⟨r,hrMem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,m,v,hu,hm,hv,rfl⟩ := (starFrame_iff ..).mp hw
    obtain ⟨σ,hs⟩ := run_of_zero_mem (.star e) ρ hu
    obtain ⟨τ,ht,hx⟩ := ih hrMem hm σ
    obtain ⟨η,hr,hy⟩ := run_of_noWrite x (.star e) τ hv
    exact ⟨η,by simpa [List.append_assoc] using star_append hs (.starStep ht hr),hy.trans hx⟩
  | capture y e ih =>
    by_cases h : y = x
    · subst y
      simp [lastFrames] at hp
      subst p
      obtain ⟨u,v,hu,hv,hpost,rfl⟩ := hw
      obtain rfl : u = [] := hu
      obtain rfl : v = [] := hpost
      obtain ⟨σ,hs⟩ := run_of_zero_mem e ρ hv
      simpa using (show ∃ τ, Run (.capture x e) ρ value τ 0 ∧ τ x = value from
        ⟨_,.capture x hs,Function.update_self ..⟩)
    · simp only [lastFrames,if_neg h] at hp
      obtain ⟨σ,hs,hx⟩ := ih hp hw ρ
      exact ⟨_,.capture y hs,by simpa [Function.update_of_ne (Ne.symm h)] using hx⟩

theorem Run.classifyLast {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (hi : i = 0) (x : ℕ) :
    (w ∈ (noWrite x e).matches' ∧ σ x = ρ x) ∨
      ∃ p ∈ lastFrames x e, p.describes w (σ x) := by
  induction h with
  | eps | letter => exact .inl ⟨rfl,rfl⟩
  | read => contradiction
  | left _ ih =>
    rcases ih hi with ⟨h,hx⟩ | ⟨p,hp,hw⟩
    · exact .inl ⟨Or.inl h,hx⟩
    · exact .inr ⟨p,List.mem_append_left _ hp,hw⟩
  | right _ ih =>
    rcases ih hi with ⟨h,hx⟩ | ⟨p,hp,hw⟩
    · exact .inl ⟨Or.inr h,hx⟩
    · exact .inr ⟨p,List.mem_append_right _ hp,hw⟩
  | @seq e f ρ σ τ u v i j hu hv ih₁ ih₂ =>
    obtain ⟨hi,hj⟩ := Nat.add_eq_zero_iff.mp hi
    rcases ih₂ hj with ⟨hf,hx⟩ | ⟨p,hp,hp'⟩
    · rcases ih₁ hi with ⟨he,hy⟩ | ⟨p,hp,hp'⟩
      · exact .inl ⟨Language.append_mem_mul he hf,hx.trans hy⟩
      · exact .inr ⟨_,List.mem_append_left _ (List.mem_map_of_mem hp),
          (CaptureFrame.append_iff ..).mpr ⟨u,v,hx.symm ▸ hp',hf,rfl⟩⟩
    · exact .inr ⟨_,List.mem_append_right _ (List.mem_map_of_mem hp),
        (CaptureFrame.prepend_iff ..).mpr ⟨u,v,hu.zero_mem hi,hp',rfl⟩⟩
  | starZero => exact .inl ⟨Language.nil_mem_kstar _, rfl⟩
  | @starStep e ρ σ τ u v i j hu hv ih₁ ih₂ =>
    obtain ⟨hi,hj⟩ := Nat.add_eq_zero_iff.mp hi
    rcases ih₂ hj with ⟨ht,hx⟩ | ⟨r,hr,hr'⟩
    · rcases ih₁ hi with ⟨he,hy⟩ | ⟨p,hp,hp'⟩
      · exact .inl ⟨mem_regex_star_cons he ht,hx.trans hy⟩
      · exact .inr ⟨_,List.mem_map_of_mem hp,(starFrame_iff ..).mpr
          ⟨[],u,v,Language.nil_mem_kstar _,hx.symm ▸ hp',ht,by simp⟩⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      obtain ⟨a,m,c,ha,hm,hc,rfl⟩ := (starFrame_iff ..).mp hr'
      exact .inr ⟨_,List.mem_map_of_mem hp,(starFrame_iff ..).mpr
        ⟨u ++ a,m,c,mem_regex_star_cons (hu.zero_mem hi) ha,hm,hc,by simp [List.append_assoc]⟩⟩
  | @capture e ρ σ u i y body ih =>
    by_cases h : y = x
    · subst y
      right
      refine ⟨⟨.epsilon,zeroRegex e,.epsilon⟩,by simp [lastFrames],?_⟩
      simp only [Function.update_self]
      exact ⟨[],[],rfl,body.zero_mem hi,rfl,by simp⟩
    · rcases ih hi with ⟨he,hx⟩ | ⟨p,hp,hw⟩
      · left
        simpa [noWrite,h,Function.update_of_ne (Ne.symm h)] using And.intro he hx
      · right
        simpa [lastFrames,h,Function.update_of_ne (Ne.symm h)] using
          (show ∃ p ∈ lastFrames x e, p.describes u (σ x) from ⟨p,hp,hw⟩)

theorem lastCapture_iff (x : ℕ) (e : Expr q) (ρ : Valuation q) (w value : Word q) :
    (∃ σ, Run e ρ w σ 0 ∧ σ x = value) ↔
      (w ∈ (noWrite x e).matches' ∧ ρ x = value) ∨
        ∃ p ∈ lastFrames x e, p.describes w value := by
  constructor
  · rintro ⟨σ,h,rfl⟩
    rcases h.classifyLast rfl x with ⟨hw,hx⟩ | hc
    · exact .inl ⟨hw,hx.symm⟩
    · exact .inr hc
  · rintro (⟨hw,rfl⟩ | ⟨p,hp,hw⟩)
    · exact run_of_noWrite x e ρ hw
    · exact run_of_lastFrame x e hp hw ρ

end BackreferenceMatching

namespace BackreferenceMatching

variable {q : ℕ}

theorem cut_accepts_iff_branches (p : ReadCut q) (w : Word q) :
    p.accepts (initial q) w ↔
      w ∈ p.unwrittenCase.matches' ∨ ∃ b ∈ p.branches, ABCBD b w := by
  constructor
  · rintro ⟨pre,σ,post,hpre,hpost,rfl⟩
    rcases hpre.classifyLast rfl p.name with ⟨h,hx⟩ | ⟨f,hf,u,v,hu,hb,hv,heq⟩
    · left
      change _ ∈ (noWrite p.name p.before).matches' * p.afterPart.matches'
      simpa [hx,initial] using Language.append_mem_mul h hpost
    · right
      refine ⟨_,List.mem_map_of_mem hf,u,σ p.name,v,post,hu,hb,hv,hpost,?_⟩
      simp [heq,List.append_assoc]
  · rintro (h | ⟨br,hm,h⟩)
    · obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp h
      obtain ⟨σ,hs,hx⟩ := run_of_noWrite p.name p.before (initial q) hu
      exact ⟨u,σ,v,hs,hv,by simp [hx,initial]⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
      obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := h
      have desc : f.describes (a ++ b ++ c) b := ⟨a,c,ha,hb,hc,rfl⟩
      obtain ⟨σ,hs,hx⟩ := run_of_lastFrame p.name p.before hf desc (initial q)
      exact ⟨_,σ,d,hs,hd,by simp [hx,List.append_assoc]⟩

theorem regularCases_iff (base : Reg q) (cs : List (ReadCut q)) (w : Word q) :
    w ∈ (regularCases base cs).matches' ↔
      w ∈ base.matches' ∨ ∃ c ∈ cs, w ∈ c.unwrittenCase.matches' := by
  induction cs with
  | nil => simp [regularCases]
  | cons c cs ih =>
    change (w ∈ c.unwrittenCase.matches' ∨ w ∈ (regularCases base cs).matches') ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | ⟨d,hd,hw⟩)
      · exact .inr ⟨c,.inl rfl,h⟩
      · exact .inl h
      · exact .inr ⟨d,.inr hd,hw⟩
    · rintro (h | ⟨d,(rfl | hd),hw⟩)
      · exact .inr (.inl h)
      · exact .inl hw
      · exact .inr (.inr ⟨d,hd,hw⟩)

theorem normalize_correct {e : Expr q} (he : BoundedUse 1 e) (w : Word q) :
    Matches e w ↔ (normalize e).accepts w := by
  rw [oneUse_iff_zero_or_single he, single_iff_readCuts]
  unfold normalize NormalForm.accepts
  simp only [regularCases_iff,List.mem_flatMap]
  constructor
  · rintro (h | ⟨c,hc,hw⟩)
    · exact .inl (.inl h)
    · rcases (cut_accepts_iff_branches c w).mp hw with h | ⟨p,hp,h⟩
      · exact .inl (.inr ⟨c,hc,h⟩)
      · exact .inr ⟨p,⟨c,hc,hp⟩,h⟩
  · rintro ((h | ⟨c,hc,hw⟩) | ⟨p,⟨c,hc,hp⟩,hw⟩)
    · exact .inl h
    · exact .inr ⟨c,hc,(cut_accepts_iff_branches c w).mpr (.inl hw)⟩
    · exact .inr ⟨c,hc,(cut_accepts_iff_branches c w).mpr (.inr ⟨p,hp,hw⟩)⟩

theorem expr_size_pos (e : Expr q) : 0 < e.size := by cases e <;> simp [Expr.size]

theorem noWrite_size (x : ℕ) (e : Expr q) : regSize (noWrite x e) ≤ e.size := by
  induction e with
  | capture y e ih =>
    by_cases h : y = x <;> simp [noWrite,h,Expr.size,regSize] <;> omega
  | _ => simp_all [noWrite,regSize,Expr.size] <;> omega

theorem lastFrames_length (x : ℕ) (e : Expr q) : (lastFrames x e).length ≤ e.size := by
  induction e with
  | capture y e ih =>
    by_cases h : y = x <;> simp [lastFrames,h,Expr.size] <;> omega
  | _ => simp_all [lastFrames,Expr.size] <;> omega

private theorem grow_seq (s t : ℕ) : 2*s^2+t+1 ≤ 2*(s+t+1)^2 := by
  nlinarith [Nat.zero_le (s*t),Nat.zero_le (t^2)]

private theorem grow_star (s : ℕ) : 2*s^2+s+2 ≤ 2*(s+1)^2 := by
  nlinarith

theorem lastFrame_sizes (x : ℕ) (e : Expr q) {f : CaptureFrame q}
    (hf : f ∈ lastFrames x e) :
    regSize f.lead ≤ 2*e.size^2 ∧ regSize f.saved ≤ e.size ∧
    regSize f.trail ≤ 2*e.size^2 := by
  induction e generalizing f with
  | zero | eps | letter | read => simp [lastFrames] at hf
  | capture y e ih =>
    by_cases h : y = x
    · subst y
      simp [lastFrames] at hf
      subst f
      have h₀ := zeroRegex_size e
      have h₁ := grow_star e.size
      simp [regSize,Expr.size]; omega
    · simp only [lastFrames,if_neg h] at hf
      obtain ⟨ha,hb,hc⟩ := ih hf
      have h₁ := grow_star e.size
      simp only [Expr.size]; omega
  | alt e g ih₁ ih₂ =>
    have l := grow_seq e.size g.size
    have r := grow_seq g.size e.size
    rw [Nat.add_comm g.size e.size] at r
    simp only [Expr.size]
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨ha,hb,hc⟩ := ih₁ h; omega
    · obtain ⟨ha,hb,hc⟩ := ih₂ h; omega
  | seq e g ih₁ ih₂ =>
    have l := grow_seq e.size g.size
    have r := grow_seq g.size e.size
    rw [Nat.add_comm g.size e.size] at r
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hb,hc⟩ := ih₁ hp
      have h₀ := noWrite_size x g
      simp only [CaptureFrame.append,regSize,Expr.size]; omega
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hb,hc⟩ := ih₂ hp
      have h₀ := zeroRegex_size e
      simp only [CaptureFrame.prepend,regSize,Expr.size]; omega
  | star e ih =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    obtain ⟨ha,hb,hc⟩ := ih hp
    have h₀ := noWrite_size x e
    have h₁ := zeroRegex_size e
    have h₂ := grow_star e.size
    simp only [starFrame,CaptureFrame.prepend,CaptureFrame.append,regSize,Expr.size]; omega

private theorem flatMap_length_le {α β : Type} (cs : List α) (f : α → List β) (m : ℕ)
    (h : ∀ c ∈ cs, (f c).length ≤ m) : (cs.flatMap f).length ≤ cs.length * m := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h₁ := h c (.head _)
    have h₂ := ih (fun d hd => h d (.tail _ hd))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

private theorem regularCases_size (base : Reg q) (cs : List (ReadCut q)) (s : ℕ)
    (h : ∀ c ∈ cs, c.before.size ≤ s ∧ regSize c.afterPart ≤ s) :
    regSize (regularCases base cs) ≤ regSize base + cs.length*(2*s+2) := by
  induction cs with
  | nil => simp [regularCases]
  | cons c cs ih =>
    obtain ⟨ha,hb⟩ := h c (.head _)
    have hc := noWrite_size c.name c.before
    have hr := ih (fun d hd => h d (.tail _ hd))
    have ht : regSize c.unwrittenCase + 1 ≤ 2*s+2 := by
      change regSize (noWrite c.name c.before) + regSize c.afterPart + 1 + 1 ≤ _
      omega
    calc
      _ = regSize (regularCases base cs) + (regSize c.unwrittenCase + 1) := by
        change regSize c.unwrittenCase + regSize (regularCases base cs) + 1 = _
        omega
      _ ≤ (regSize base + cs.length*(2*s+2)) + (2*s+2) := Nat.add_le_add hr ht
      _ = _ := by rw [List.length_cons,Nat.succ_mul cs.length (2*s+2),Nat.add_assoc]

/-- The componentwise output bounds of the one-use normal form. -/
theorem normalize_sizes (e : Expr q) :
    (normalize e).branches.length ≤ e.size^2 ∧
    regSize (normalize e).regular ≤ 5*e.size^2 ∧
    ∀ p ∈ (normalize e).branches, regSize p.first ≤ 2*e.size^2 ∧
      regSize p.copy ≤ e.size ∧ regSize p.middle ≤ 2*e.size^2 ∧ regSize p.last ≤ e.size := by
  have hcuts := readCuts_length e
  constructor
  · apply (flatMap_length_le (readCuts e) ReadCut.branches e.size ?_).trans
    · simpa [pow_two] using Nat.mul_le_mul_right e.size hcuts
    · intro c hc
      simpa [ReadCut.branches] using (lastFrames_length c.name c.before).trans (readCut_sizes hc).1
  constructor
  · have h₁ := regularCases_size (zeroRegex e) (readCuts e) e.size (fun _ hc => readCut_sizes hc)
    have h₂ := Nat.mul_le_mul_right (2*e.size+2) hcuts
    have h₃ := zeroRegex_size e
    have h₄ := expr_size_pos e
    change regSize (regularCases _ _) ≤ _
    have h₅ := Nat.mul_le_mul_left e.size h₄
    nlinarith
  · intro p hp
    obtain ⟨c,hc,hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp'
    obtain ⟨ha,hb,hc'⟩ := lastFrame_sizes c.name c.before hf
    obtain ⟨hl,hr⟩ := readCut_sizes hc
    have hm : c.before.size^2 ≤ e.size^2 := Nat.pow_le_pow_left hl 2
    exact ⟨by simpa [ReadCut.branch] using ha.trans (Nat.mul_le_mul_left 2 hm),
      hb.trans hl,by simpa [ReadCut.branch] using hc'.trans (Nat.mul_le_mul_left 2 hm),hr⟩

end BackreferenceMatching

namespace BackreferenceMatching

variable {q : ℕ}

theorem input_size_bounds (e : Expr q) :
    e.size ≤ (exprCode e).length ∧ (exprCode e).length ≤ 2 * e.size := by
  suffices h : ∀ xs : List ℕ, e.size ≤ (exprCodeWith xs e).length ∧
      (exprCodeWith xs e).length ≤ 2*e.size from h _
  intro xs
  induction e <;> simp_all [exprCodeWith,Expr.size] <;> omega

theorem regCode_length_le (r : Reg q) : (regCode r).length ≤ 2 * regSize r := by
  induction r <;> simp_all [regCode,regSize] <;> omega

theorem branchCode_length_le (p : Branch q) : p.code.length ≤ 2 * p.size := by
  have ha := regCode_length_le p.first
  have hb := regCode_length_le p.copy
  have hc := regCode_length_le p.middle
  have hd := regCode_length_le p.last
  simp only [Branch.code,Branch.size,List.length_append]
  omega

private theorem flatMap_bound {α β : Type} (f : α → List β) (l : List α) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (.head _)
    have hl := ih (fun b hb => h b (.tail _ hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

theorem normalize_output_length (e : Expr q) :
    (normalize e).code.length ≤ 23 * e.size^4 := by
  obtain ⟨hcount,hregular,hbranches⟩ := normalize_sizes e
  have hp : e.size ≤ e.size^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left e.size (expr_size_pos e)
  have positive : 1 ≤ e.size^2 := (expr_size_pos e).trans_le hp
  have hreg := regCode_length_le (normalize e).regular
  have hpiece : ∀ p ∈ (normalize e).branches, p.code.length ≤ 12*e.size^2 := by
    intro p hm
    obtain ⟨ha,hb,hc,hd⟩ := hbranches p hm
    have hlen := branchCode_length_le p
    unfold Branch.size at hlen
    omega
  have hflat := flatMap_bound Branch.code (normalize e).branches _ hpiece
  have hmul := Nat.mul_le_mul_right (12*e.size^2) hcount
  have hh : e.size^2 ≤ e.size^4 := by
    calc
      e.size^2 ≤ e.size^2*e.size^2 := by simpa using Nat.mul_le_mul_left (e.size^2) positive
      _ = _ := by ring
  rw [show e.size^2*(12*e.size^2) = 12*e.size^4 by ring] at hmul
  simp only [NormalForm.code,List.length_append,List.length_cons]
  omega

theorem normalSize_of_five_le (e : Expr q) {c : ℕ} (hc : 5 ≤ c) :
    NormalSize c e.size (normalize e) := by
  obtain ⟨hk,hr,hb⟩ := normalize_sizes e
  have big := Nat.mul_le_mul_right (e.size^2) hc
  have lin : e.size ≤ c * e.size := by
    simpa using Nat.mul_le_mul_right e.size (show 1 ≤ c by omega)
  unfold NormalSize
  refine ⟨by omega,hr.trans big,?_⟩
  intro p hp
  obtain ⟨ha,hb',hm,hd⟩ := hb p hp
  exact ⟨by omega,hb'.trans lin,by omega,hd.trans lin⟩

end BackreferenceMatching

open BackreferenceMatching

theorem solution (q : ℕ) (e : Expr q) :
    NormalSize 5 e.size (normalize e) ∧ (normalize e).code.length ≤ 23*e.size^4 ∧
    (BoundedUse 1 e → ∀ w, Matches e w ↔ (normalize e).accepts w) :=
  ⟨normalSize_of_five_le e le_rfl,normalize_output_length e,fun h w => normalize_correct h w⟩
