-- Prove2me | solution 1 for CliffordCert.Optimal.radical_repair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:11.289036+00:00
-- url     : https://prove2.me/submissions/34a6df6f-42ab-4df6-9fcb-32b7f06f9b83

import Theorems.hex_d9.hex_e6.Thm_CliffordCert_Optimal_finite_field_spread
import Definitions.hex_0b.hex_91.Def_CliffordCert_Optimal_symplectic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open CliffordCert.Optimal
namespace RRLib
variable {N : ℕ}
lemma zmod2_eq_one {x : F₂} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl
lemma symm_of {B : Form N} (hB : IsSymplectic B) (v w : Binary N) : B v w = B w v := by
  have h := hB.1 (v + w)
  simp only [map_add, LinearMap.add_apply, hB.1 v, hB.1 w, zero_add, add_zero] at h
  have : B v w = -B w v := eq_neg_of_add_eq_zero_right h
  rw [this, ZMod.neg_eq_self_mod_two]
lemma mem_perp {B : Form N} {W : Submodule F₂ (Binary N)} {v : Binary N} :
    v ∈ perpendicular B W ↔ ∀ w ∈ W, B v w = 0 := Iff.rfl
lemma nondeg_iff {B : Form N} {W : Submodule F₂ (Binary N)} :
    Nondegenerate B W ↔ ∀ v ∈ W, (∀ w ∈ W, B v w = 0) → v = 0 := by
  unfold Nondegenerate radical
  constructor
  · intro h v hv hvw
    have : v ∈ W ⊓ perpendicular B W := ⟨hv, hvw⟩
    rw [h] at this
    exact (Submodule.mem_bot F₂).1 this
  · intro h
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot F₂).2 (h v hv.1 hv.2)
lemma top_nondeg {B : Form N} (hB : IsSymplectic B) : Nondegenerate B ⊤ := by
  rw [nondeg_iff]
  intro v _ h
  exact hB.2 v (fun w => h w trivial)
lemma exists_pair {B : Form N} {S : Submodule F₂ (Binary N)} (hS : Nondegenerate B S)
    {e : Binary N} (he : e ∈ S) (hne : e ≠ 0) : ∃ f ∈ S, B e f = 1 := by
  by_contra hc
  push Not at hc
  apply hne
  rw [nondeg_iff] at hS
  refine hS e he (fun w hw => ?_)
  by_contra h2
  exact hc w hw (zmod2_eq_one h2)
lemma sup_nondeg {B : Form N} (hB : IsSymplectic B) {H E : Submodule F₂ (Binary N)}
    (hH : Nondegenerate B H) (hE : Nondegenerate B E) (hEH : E ≤ perpendicular B H) :
    Nondegenerate B (H ⊔ E) ∧ Disjoint H E := by
  have hdisj : Disjoint H E := by
    rw [Submodule.disjoint_def]
    intro x hxH hxE
    exact (nondeg_iff.1 hH) x hxH (fun w hw => hEH hxE w hw)
  refine ⟨?_, hdisj⟩
  rw [nondeg_iff]
  intro x hx hperp
  obtain ⟨h0, hh0, e0, he0, rfl⟩ := Submodule.mem_sup.1 hx
  have h1 : h0 = 0 := by
    refine (nondeg_iff.1 hH) h0 hh0 (fun w hw => ?_)
    have := hperp w (Submodule.mem_sup_left hw)
    have he0w : B e0 w = 0 := hEH he0 w hw
    simpa [map_add, LinearMap.add_apply, he0w] using this
  subst h1
  have h2 : e0 = 0 := by
    refine (nondeg_iff.1 hE) e0 he0 (fun w hw => ?_)
    have := hperp w (Submodule.mem_sup_right hw)
    simpa using this
  simp [h2]
def plane (e f : Binary N) : Submodule F₂ (Binary N) := Submodule.span F₂ {e, f}
lemma mem_plane_iff {e f v : Binary N} : v ∈ plane e f ↔ ∃ a b : F₂, a • e + b • f = v := by
  unfold plane
  rw [Submodule.mem_span_pair]
lemma plane_facts {B : Form N} (hB : IsSymplectic B) {e f : Binary N} (hef : B e f = 1) :
    Nondegenerate B (plane e f) ∧ Module.finrank F₂ (plane e f) = 2 := by
  have hfe : B f e = 1 := by rw [symm_of hB]; exact hef
  have coeff : ∀ a b : F₂, B (a • e + b • f) f = a ∧ B (a • e + b • f) e = b := by
    intro a b
    simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hef, hfe, hB.1 e, hB.1 f]
  constructor
  · rw [nondeg_iff]
    intro v hv hvw
    obtain ⟨a, b, rfl⟩ := mem_plane_iff.1 hv
    have h1 := hvw f (Submodule.subset_span (by simp))
    have h2 := hvw e (Submodule.subset_span (by simp))
    rw [(coeff a b).1] at h1
    rw [(coeff a b).2] at h2
    simp [h1, h2]
  · have hli : LinearIndependent F₂ ![e, f] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have := coeff a b
      rw [hab] at this
      simp at this
      exact ⟨this.1.symm, this.2.symm⟩
    have := finrank_span_eq_card hli
    have hr : Set.range ![e, f] = ({e, f} : Set (Binary N)) := by
      ext x; simp [eq_comm, or_comm]
    unfold plane
    rw [← hr, this]; simp
lemma split_plane {B : Form N} (hB : IsSymplectic B) {S : Submodule F₂ (Binary N)}
    (hS : Nondegenerate B S) {e f : Binary N} (he : e ∈ S) (hf : f ∈ S) (hef : B e f = 1) :
    Nondegenerate B (S ⊓ perpendicular B (plane e f)) ∧
    plane e f ⊔ (S ⊓ perpendicular B (plane e f)) = S ∧
    Disjoint (plane e f) (S ⊓ perpendicular B (plane e f)) ∧
    Module.finrank F₂ S = 2 + Module.finrank F₂ ↥(S ⊓ perpendicular B (plane e f)) := by
  have hfe : B f e = 1 := by rw [symm_of hB]; exact hef
  obtain ⟨hPn, hP2⟩ := plane_facts hB hef
  have mem_perp_plane : ∀ x, x ∈ perpendicular B (plane e f) ↔ B x e = 0 ∧ B x f = 0 := by
    intro x
    constructor
    · intro hx
      exact ⟨hx e (Submodule.subset_span (by simp)), hx f (Submodule.subset_span (by simp))⟩
    · rintro ⟨h1, h2⟩ w hw
      obtain ⟨a, b, rfl⟩ := mem_plane_iff.1 hw
      simp [h1, h2]
  have proj : ∀ s : Binary N, s - (B s f • e + B s e • f) ∈ perpendicular B (plane e f) := by
    intro s
    rw [mem_perp_plane]
    constructor <;>
      simp [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, hef, hfe, hB.1 e, hB.1 f]
  have hPS : plane e f ≤ S := by
    unfold plane
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact he
    · exact hf
  have hsup : plane e f ⊔ (S ⊓ perpendicular B (plane e f)) = S := by
    apply le_antisymm (sup_le hPS inf_le_left)
    intro s hs
    have hp : B s f • e + B s e • f ∈ plane e f := mem_plane_iff.2 ⟨_, _, rfl⟩
    have : s = (B s f • e + B s e • f) + (s - (B s f • e + B s e • f)) := by abel
    rw [this]
    exact Submodule.add_mem_sup hp ⟨S.sub_mem hs (hPS hp), proj s⟩
  have hdisj : Disjoint (plane e f) (S ⊓ perpendicular B (plane e f)) := by
    rw [Submodule.disjoint_def]
    intro x hx hx2
    exact (nondeg_iff.1 hPn) x hx (fun w hw => hx2.2 w hw)
  refine ⟨?_, hsup, hdisj, ?_⟩
  · rw [nondeg_iff]
    intro x hx hxw
    refine (nondeg_iff.1 hS) x hx.1 (fun w hw => ?_)
    have hp : B w f • e + B w e • f ∈ plane e f := mem_plane_iff.2 ⟨_, _, rfl⟩
    have h1 : B x (B w f • e + B w e • f) = 0 := by
      have := (mem_perp_plane x).1 hx.2
      simp [map_add, map_smul, this.1, this.2]
    have h2 := hxw (w - (B w f • e + B w e • f)) ⟨S.sub_mem hw (hPS hp), proj w⟩
    have : w = (B w f • e + B w e • f) + (w - (B w f • e + B w e • f)) := by abel
    rw [this, map_add, h1, h2, add_zero]
  · have := Submodule.finrank_sup_add_finrank_inf_eq (plane e f) (S ⊓ perpendicular B (plane e f))
    rw [hsup, disjoint_iff.1 hdisj, finrank_bot, add_zero, hP2] at this
    exact this
structure PFam (B : Form N) (S : Submodule F₂ (Binary N)) (h : ℕ) where
  e : Fin h → Binary N
  f : Fin h → Binary N
  he : ∀ i, e i ∈ S
  hf : ∀ i, f i ∈ S
  hef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0
  hee : ∀ i j, B (e i) (e j) = 0
  hff : ∀ i j, B (f i) (f j) = 0
lemma exists_pfam {B : Form N} (hB : IsSymplectic B) :
    ∀ (d : ℕ) (S : Submodule F₂ (Binary N)), Module.finrank F₂ S = d → Nondegenerate B S →
      ∃ h, 2 * h = d ∧ Nonempty (PFam B S h) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro S hd hS
  by_cases hbot : S = ⊥
  · subst hbot
    refine ⟨0, by simp at hd; omega, ⟨⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩
  obtain ⟨e, he, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨f, hf, hef⟩ := exists_pair hS he hne
  obtain ⟨hS'n, -, -, hdim⟩ := split_plane hB hS he hf hef
  set S' := S ⊓ perpendicular B (plane e f)
  obtain ⟨h', hh', ⟨F⟩⟩ := ih (Module.finrank F₂ S') (by omega) S' rfl hS'n
  have hfe : B f e = 1 := by rw [symm_of hB]; exact hef
  have perpE : ∀ i, B (F.e i) e = 0 ∧ B (F.e i) f = 0 := fun i =>
    ⟨(F.he i).2 e (Submodule.subset_span (by simp)), (F.he i).2 f (Submodule.subset_span (by simp))⟩
  have perpF : ∀ i, B (F.f i) e = 0 ∧ B (F.f i) f = 0 := fun i =>
    ⟨(F.hf i).2 e (Submodule.subset_span (by simp)), (F.hf i).2 f (Submodule.subset_span (by simp))⟩
  refine ⟨h' + 1, by omega, ⟨⟨Fin.cons e F.e, Fin.cons f F.f, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i; refine Fin.cases he (fun i => (F.he i).1) i
  · intro i; refine Fin.cases hf (fun i => (F.hf i).1) i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hef]
    · simp [symm_of hB e, (perpF j).1, (Fin.succ_ne_zero j).symm]
    · simp [(perpE i).2, (Fin.succ_ne_zero i)]
    · simp [F.hef i j, Fin.succ_inj]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hB.1 e]
    · simp [symm_of hB e, (perpE j).1]
    · simp [(perpE i).1]
    · simp [F.hee i j]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hB.1 f]
    · simp [symm_of hB f, (perpF j).2]
    · simp [(perpF i).2]
    · simp [F.hff i j]
lemma iso_completion {B : Form N} (hB : IsSymplectic B) :
    ∀ (d : ℕ) (S0 A : Submodule F₂ (Binary N)), Module.finrank F₂ A = d →
      Nondegenerate B S0 → A ≤ S0 → IsIsotropic B A →
      ∃ E : Submodule F₂ (Binary N), A ≤ E ∧ E ≤ S0 ∧ Nondegenerate B E ∧
        Module.finrank F₂ E = 2 * d := by
  intro d
  induction d with
  | zero =>
    intro S0 A hd _ _ _
    have : A = ⊥ := Submodule.finrank_eq_zero.1 hd
    subst this
    refine ⟨⊥, le_rfl, bot_le, ?_, by simp⟩
    rw [nondeg_iff]; intro v hv _; exact (Submodule.mem_bot F₂).1 hv
  | succ d ih =>
    intro S0 A hd hS0 hAS hiso
    have hbot : A ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hd; omega
    obtain ⟨e, he, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨f, hf, hef⟩ := exists_pair hS0 (hAS he) hne
    obtain ⟨hS'n, -, hdisjS', -⟩ := split_plane hB hS0 (hAS he) hf hef
    have hPn := (plane_facts hB hef).1
    have hP2 := (plane_facts hB hef).2
    set A' := A ⊓ perpendicular B (plane e f)
    have hfe : B f e = 1 := by rw [symm_of hB]; exact hef
    have hdec : ∀ a ∈ A, a - B a f • e ∈ A' := by
      intro a ha
      refine ⟨A.sub_mem ha (A.smul_mem _ he), ?_⟩
      intro w hw
      obtain ⟨x, y, rfl⟩ := mem_plane_iff.1 hw
      have hae : B a e = 0 := hiso a ha e he
      simp [map_add, map_sub, map_smul, LinearMap.sub_apply, hae, hef, hB.1 e]
    have hsupA : Submodule.span F₂ {e} ⊔ A' = A := by
      apply le_antisymm
      · exact sup_le (by rw [Submodule.span_le]; simpa using he) inf_le_left
      · intro a ha
        have : a = B a f • e + (a - B a f • e) := by abel
        rw [this]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) (hdec a ha)
    have hdisjA : Disjoint (Submodule.span F₂ {e}) A' := by
      rw [Submodule.disjoint_def]
      intro x hx hx2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have := hx2.2 f (Submodule.subset_span (by simp))
      simp [hef] at this
      simp [this]
    have hdA' : Module.finrank F₂ A' = d := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F₂ {e}) A'
      rw [hsupA, disjoint_iff.1 hdisjA, finrank_bot, add_zero, finrank_span_singleton hne] at this
      omega
    obtain ⟨E', hAE', hE'S, hE'n, hE'd⟩ := ih (S0 ⊓ perpendicular B (plane e f)) A' hdA' hS'n
      (fun x hx => ⟨hAS hx.1, hx.2⟩) (fun v hv w hw => hiso v hv.1 w hw.1)
    have hE'perp : E' ≤ perpendicular B (plane e f) := fun x hx => (hE'S hx).2
    obtain ⟨hEn, hdisjE⟩ := sup_nondeg hB hPn hE'n hE'perp
    refine ⟨plane e f ⊔ E', ?_, ?_, hEn, ?_⟩
    · intro a ha
      have : a = B a f • e + (a - B a f • e) := by abel
      rw [this]
      exact Submodule.add_mem_sup (mem_plane_iff.2 ⟨B a f, 0, by simp⟩) (hAE' (hdec a ha))
    · refine sup_le ?_ (hE'S.trans inf_le_left)
      unfold plane; rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hAS he
      · exact hf
    · have := Submodule.finrank_sup_add_finrank_inf_eq (plane e f) E'
      rw [disjoint_iff.1 hdisjE, finrank_bot, add_zero, hP2, hE'd] at this
      omega
section fam
variable {B : Form N} {S : Submodule F₂ (Binary N)} {h : ℕ}
def PFam.fam (F : PFam B S h) : Fin h ⊕ Fin h → Binary N := Sum.elim F.e F.f
lemma PFam.fam_mem (F : PFam B S h) (j : Fin h ⊕ Fin h) : F.fam j ∈ S := by
  rcases j with i | i
  · exact F.he i
  · exact F.hf i
lemma PFam.coeff (hB : IsSymplectic B) (F : PFam B S h) (c : Fin h ⊕ Fin h → F₂) (i : Fin h) :
    B (∑ j, c j • F.fam j) (F.f i) = c (.inl i) ∧ B (∑ j, c j • F.fam j) (F.e i) = c (.inr i) := by
  constructor
  · rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type]
    simp [PFam.fam, F.hef, F.hff]
  · rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type]
    simp [PFam.fam, F.hee, fun k => symm_of hB (F.f k) (F.e i), F.hef]
lemma PFam.linInd (hB : IsSymplectic B) (F : PFam B S h) : LinearIndependent F₂ F.fam := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  rcases j with i | i
  · have := (F.coeff hB c i).1; rw [hc] at this; simpa using this.symm
  · have := (F.coeff hB c i).2; rw [hc] at this; simpa using this.symm
lemma PFam.span_eq (hB : IsSymplectic B) (F : PFam B S h)
    (hd : Module.finrank F₂ S = 2 * h) :
    Submodule.span F₂ (Set.range F.fam) = S := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact F.fam_mem j
  · rw [finrank_span_eq_card (F.linInd hB), hd]; simp; ring
lemma PFam.proj (hB : IsSymplectic B) (F : PFam B S h) (hd : Module.finrank F₂ S = 2 * h)
    (v : Binary N) : ∃ s ∈ S, v - s ∈ perpendicular B S := by
  let c : Fin h ⊕ Fin h → F₂ := Sum.elim (fun i => B v (F.f i)) (fun i => B v (F.e i))
  refine ⟨∑ j, c j • F.fam j, S.sum_mem (fun j _ => S.smul_mem _ (F.fam_mem j)), ?_⟩
  intro w hw
  rw [← F.span_eq hB hd] at hw
  have key : ∀ j, B (v - ∑ j, c j • F.fam j) (F.fam j) = 0 := by
    intro j
    rcases j with i | i
    · show B (v - ∑ j, c j • F.fam j) (F.e i) = 0
      rw [map_sub, LinearMap.sub_apply, (F.coeff hB c i).2]; simp [c]
    · show B (v - ∑ j, c j • F.fam j) (F.f i) = 0
      rw [map_sub, LinearMap.sub_apply, (F.coeff hB c i).1]; simp [c]
  have hle : Submodule.span F₂ (Set.range F.fam) ≤ LinearMap.ker (B (v - ∑ j, c j • F.fam j)) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact key j
  exact hle hw
lemma PFam.nondeg (hB : IsSymplectic B) (F : PFam B S h) (hd : Module.finrank F₂ S = 2 * h) :
    Nondegenerate B S := by
  rw [nondeg_iff]
  intro x hx hxw
  rw [← F.span_eq hB hd] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).1 hx
  have hc : ∀ j, c j = 0 := by
    intro j
    rcases j with i | i
    · rw [← (F.coeff hB c i).1]; exact hxw _ (F.hf i)
    · rw [← (F.coeff hB c i).2]; exact hxw _ (F.he i)
  simp [hc]
end fam
lemma perp_facts {B : Form N} (hB : IsSymplectic B) {S : Submodule F₂ (Binary N)}
    (hS : Nondegenerate B S) :
    S ⊔ perpendicular B S = ⊤ ∧ Disjoint S (perpendicular B S) ∧
      Nondegenerate B (perpendicular B S) ∧
      Module.finrank F₂ S + Module.finrank F₂ (perpendicular B S) = N := by
  obtain ⟨h, hd, ⟨F⟩⟩ := exists_pfam hB _ S rfl hS
  have htop : S ⊔ perpendicular B S = ⊤ := by
    rw [eq_top_iff]; intro v _
    obtain ⟨s, hs, hvs⟩ := F.proj hB hd.symm v
    have : v = s + (v - s) := by abel
    rw [this]; exact Submodule.add_mem_sup hs hvs
  have hdisj : Disjoint S (perpendicular B S) := disjoint_iff.2 hS
  refine ⟨htop, hdisj, ?_, ?_⟩
  · rw [nondeg_iff]; intro x hx hxw
    apply hB.2 x; intro w
    have hw : w ∈ S ⊔ perpendicular B S := htop ▸ Submodule.mem_top
    obtain ⟨s, hs, p, hp, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, hx s hs, hxw p hp, add_zero]
  · have := Submodule.finrank_sup_add_finrank_inf_eq S (perpendicular B S)
    rw [htop, disjoint_iff.1 hdisj, finrank_bot, add_zero, finrank_top,
      Module.finrank_fin_fun] at this
    omega
lemma split_radical {B : Form N} (hB : IsSymplectic B) (W : Submodule F₂ (Binary N)) :
    ∃ U : Submodule F₂ (Binary N), U ⊔ radical B W = W ∧ Disjoint U (radical B W) ∧
      Nondegenerate B U ∧ Even (Module.finrank F₂ U) ∧
      Module.finrank F₂ W = Module.finrank F₂ U + Module.finrank F₂ (radical B W) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl ((radical B W).comap W.subtype)
  set U := q.map W.subtype
  have hUW : U ≤ W := Submodule.map_subtype_le W q
  have hRW : radical B W ≤ W := inf_le_left
  have hsup : U ⊔ radical B W = W := by
    apply le_antisymm (sup_le hUW hRW)
    intro w hw
    have : (⟨w, hw⟩ : W) ∈ (radical B W).comap W.subtype ⊔ q := by
      rw [hq.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 this
    have : w = (b : Binary N) + (a : Binary N) := by
      rw [← Submodule.coe_add, add_comm, hab]
    rw [this]
    exact Submodule.add_mem_sup ⟨b, hb, rfl⟩ ha
  have hdisj : Disjoint U (radical B W) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨y, hy, rfl⟩ hx
    have : y ∈ (radical B W).comap W.subtype ⊓ q := ⟨hx, hy⟩
    rw [hq.inf_eq_bot] at this
    simp [(Submodule.mem_bot F₂).1 this]
  have hUn : Nondegenerate B U := by
    rw [nondeg_iff]
    intro x hx hxw
    have hxR : x ∈ radical B W := by
      refine ⟨hUW hx, fun w hw => ?_⟩
      rw [← hsup] at hw
      obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add, hxw u hu, zero_add, symm_of hB]
      exact hr.2 x (hUW hx)
    exact (Submodule.disjoint_def.1 hdisj) x hx hxR
  obtain ⟨h, hd, -⟩ := exists_pfam hB _ U rfl hUn
  refine ⟨U, hsup, hdisj, hUn, ⟨h, by omega⟩, ?_⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq U (radical B W)
  rw [hsup, disjoint_iff.1 hdisj, finrank_bot, add_zero] at this
  exact this
end RRLib
open CliffordCert.Optimal RRLib
attribute [local instance] Classical.propDecidable Classical.decEq
lemma RR_mem_options {N : ℕ} (B : Form N) (W : Submodule F₂ (Binary N))
    (S0 : List (Submodule F₂ (Binary N)))
    (hlen : S0.length ≤ repairCost (Module.finrank F₂ (radical B W))) :
    S0 ∈ repairOptions B W := by
  unfold repairOptions
  rw [List.mem_flatMap]
  refine ⟨⟨S0.length, by omega⟩, List.mem_finRange _, ?_⟩
  rw [List.mem_map]
  letI := Fintype.ofFinite (Submodule F₂ (Binary N))
  exact ⟨S0.get, Finset.mem_toList.2 (Finset.mem_univ _), List.ofFn_get S0⟩
lemma RR_len_options {N : ℕ} (B : Form N) (W : Submodule F₂ (Binary N))
    (S : List (Submodule F₂ (Binary N))) (hS : S ∈ repairOptions B W) :
    S.length ≤ repairCost (Module.finrank F₂ (radical B W)) := by
  unfold repairOptions at hS
  rw [List.mem_flatMap] at hS
  obtain ⟨l, -, hl⟩ := hS
  rw [List.mem_map] at hl
  obtain ⟨f, -, rfl⟩ := hl
  rw [List.length_ofFn]
  have := l.isLt
  omega
lemma RR_search {N : ℕ} (B : Form N) (W : Submodule F₂ (Binary N))
    (S0 : List (Submodule F₂ (Binary N)))
    (hlen : S0.length ≤ repairCost (Module.finrank F₂ (radical B W)))
    (hS0 : repairCheck B W S0) :
    ∃ S, repairCheck B W S ∧ S.length ≤ repairCost (Module.finrank F₂ (radical B W)) ∧
      repairSearch B W = some S := by
  unfold repairSearch
  cases hfind : (repairOptions B W).find? (fun S => decide (repairCheck B W S)) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hfind S0 (RR_mem_options B W S0 hlen)
    simp [hS0] at this
  | some S =>
    refine ⟨S, ?_, RR_len_options B W S (List.mem_of_find?_eq_some hfind), rfl⟩
    have := List.find?_some hfind
    simpa using this
theorem solution {N : ℕ} (B : Form N) (hB : IsSymplectic B)
    (W : Submodule F₂ (Binary N)) (hW : Even (Module.finrank F₂ W)) :
    let t := Module.finrank F₂ (radical B W)
    Even t ∧
    (∃ S : List (Submodule F₂ (Binary N)),
      repairCheck B W S ∧ S.length ≤ repairCost t ∧ repairSearch B W = some S) ∧
    repairCost t ≤ 2^t ∧ (repairCost t : ℝ) ≤ (2*(2 : ℝ)^t+1)/3 := by
  intro t
  obtain ⟨U, hsup, hdisj, hUn, hUe, hdimW⟩ := split_radical hB W
  have ht : Even t := by rw [hdimW] at hW; exact (Nat.even_add.1 hW).1 hUe
  obtain ⟨a, ha⟩ := ht
  have hta : t = a + a := ha
  refine ⟨⟨a, ha⟩, ?_, ?_, ?_⟩
  · by_cases ha0 : a = 0
    · have hR : radical B W = ⊥ := by
        apply Submodule.finrank_eq_zero.1
        show t = 0
        omega
      refine RR_search B W [W] ?_ ⟨?_, ?_⟩
      · show 1 ≤ repairCost t
        simp [repairCost, show t = 0 by omega]
      · intro v hv; exact ⟨W, List.mem_singleton_self W, hv⟩
      · intro U' hU'
        rw [List.mem_singleton] at hU'
        subst hU'
        exact ⟨rfl, hR⟩
    · obtain ⟨hcard, hfin, hcardopt, hcov, hdim, -⟩ := finite_field_spread a (by omega)
      haveI : FiniteDimensional F₂ (SpreadField a) := Module.finite_of_finrank_pos (by omega)
      set R := radical B W with hRdef
      have hRdim : Module.finrank F₂ R = a + a := hta
      let φ : (SpreadField a × SpreadField a) ≃ₗ[F₂] R :=
        LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod, hfin, hRdim])
      let ψ : (SpreadField a × SpreadField a) →ₗ[F₂] Binary N := R.subtype ∘ₗ φ.toLinearMap
      have ψinj : Function.Injective ψ := by
        intro x y hxy
        have : φ x = φ y := Subtype.ext hxy
        exact φ.injective this
      let A : Option (SpreadField a) → Submodule F₂ (Binary N) := fun b => (spreadLine a b).map ψ
      have hAR : ∀ b, A b ≤ R := by
        rintro b _ ⟨z, -, rfl⟩
        exact (φ z).2
      have hAdim : ∀ b, Module.finrank F₂ (A b) = a := by
        intro b
        rw [← (Submodule.equivMapOfInjective ψ ψinj (spreadLine a b)).finrank_eq, hdim b]
      have hUW : U ≤ W := hsup ▸ le_sup_left
      have hRperpU : R ≤ perpendicular B U := fun x hx u hu => hx.2 u (hUW hu)
      have hpUn : Nondegenerate B (perpendicular B U) := (perp_facts hB hUn).2.2.1
      have hT : ∀ b, ∃ T : Submodule F₂ (Binary N), A b ≤ T ∧ T ≤ perpendicular B U ∧
          Nondegenerate B T ∧ Module.finrank F₂ T = 2 * a := by
        intro b
        exact iso_completion hB a (perpendicular B U) (A b) (hAdim b) hpUn
          ((hAR b).trans hRperpU)
          (fun v hv w hw => (hAR b hv).2 w (hAR b hw).1)
      choose T hTA hTU hTn hTd using hT
      let S : Option (SpreadField a) → Submodule F₂ (Binary N) := fun b => U ⊔ T b
      have hS : ∀ b, Nondegenerate B (S b) ∧ Module.finrank F₂ (S b) = Module.finrank F₂ W := by
        intro b
        obtain ⟨hn, hd⟩ := sup_nondeg hB hUn (hTn b) (hTU b)
        refine ⟨hn, ?_⟩
        have := Submodule.finrank_sup_add_finrank_inf_eq U (T b)
        rw [disjoint_iff.1 hd, finrank_bot, add_zero, hTd b] at this
        show Module.finrank F₂ ↥(U ⊔ T b) = _
        rw [this, hdimW]
        show _ = Module.finrank F₂ U + t
        omega
      letI : Fintype (SpreadField a) := Fintype.ofFinite _
      let L : List (Submodule F₂ (Binary N)) :=
        (Finset.univ : Finset (Option (SpreadField a))).toList.map S
      refine RR_search B W L ?_ ⟨?_, ?_⟩
      · show L.length ≤ repairCost t
        simp only [L, List.length_map, Finset.length_toList, Finset.card_univ]
        rw [← Nat.card_eq_fintype_card, hcardopt]
        simp [repairCost, show t ≠ 0 by omega, show t / 2 = a by omega]
      · intro v hv
        rw [← hsup] at hv
        obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 hv
        obtain ⟨b, hb⟩ := hcov (φ.symm ⟨r, hr⟩)
        refine ⟨S b, List.mem_map.2 ⟨b, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, ?_⟩
        have hrA : r ∈ A b := ⟨φ.symm ⟨r, hr⟩, hb, by simp [ψ]⟩
        exact Submodule.add_mem_sup hu (hTA b hrA)
      · intro U' hU'
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hU'
        exact ⟨(hS b).2, (hS b).1⟩
  · unfold repairCost
    split_ifs with h0
    · simp [h0]
    · rw [show t / 2 = a by omega, hta, pow_add]
      have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
  · unfold repairCost
    split_ifs with h0
    · simp [h0]; norm_num
    · rw [show t / 2 = a by omega, hta, pow_add]
      have : (2 : ℝ) ≤ 2 ^ a := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
      push_cast
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
