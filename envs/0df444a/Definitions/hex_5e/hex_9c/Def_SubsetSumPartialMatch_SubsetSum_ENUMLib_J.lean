-- Prove2me | Definitions.hex_5e.hex_9c.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_J
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_J
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:55:25.58433+00:00
-- url     : https://prove2.me/theorems/5e9cf0a0-7725-40c4-8f58-e9d7a592e93d
-- title:
--   ENUM library J: register load/store blocks and the split-point arithmetic
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. It provides verified straight-line blocks that load registers from and store registers to the parameter frame, and arithmetic facts about the split point $\ell$ (in particular $n/3+\ell\le n$).
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_0c.hex_f5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_FH
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def ldOps : List (ℕ × ℕ) → List Op
  | [] => []
  | (r, i) :: l => [.set 98 (i : ℤ), .rd r 99 98] ++ ldOps l

def stOps : List (ℕ × ℕ) → List Op
  | [] => []
  | (r, i) :: l => [.set 98 (i : ℤ), .wr 99 98 r] ++ stOps l

section LS
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem ldOps_length (l : List (ℕ × ℕ)) : (ldOps l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨r, i⟩ := p; simp [ldOps, ih]; ring

theorem stOps_length (l : List (ℕ × ℕ)) : (stOps l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨r, i⟩ := p; simp [stOps, ih]; ring

theorem ldOps_regs (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.1 < 100) : ∀ o ∈ ldOps l, o.regs := by
  induction l with
  | nil => simp [ldOps]
  | cons p l ih =>
    obtain ⟨r, i⟩ := p
    intro o ho
    simp only [ldOps, List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | rfl | ho
    · simp [Op.regs]
    · simp [Op.regs]; exact h _ List.mem_cons_self
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) o ho

theorem stOps_regs (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.1 < 100) : ∀ o ∈ stOps l, o.regs := by
  induction l with
  | nil => simp [stOps]
  | cons p l ih =>
    obtain ⟨r, i⟩ := p
    intro o ho
    simp only [stOps, List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | rfl | ho
    · simp [Op.regs]
    · simp [Op.regs]; exact h _ List.mem_cons_self
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) o ho

theorem ld_run (PF : ℕ) (hPF : PF ≠ 1) : ∀ (l : List (ℕ × ℕ)) (σ : St), σ 1 99 = PF →
    (∀ p ∈ l, p.1 ≠ 99 ∧ p.1 ≠ 98) → (l.map Prod.fst).Nodup →
    (∀ p ∈ l, runOps low (ldOps l) σ 1 p.1 = σ PF p.2) ∧
    (∀ r, r ≠ 98 → r ∉ l.map Prod.fst → runOps low (ldOps l) σ 1 r = σ 1 r) ∧
    (∀ t i, t ≠ 1 → runOps low (ldOps l) σ t i = σ t i)
  | [], σ, _, _, _ => ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | (r, i) :: l, σ, h99, hr, hnd => by
    have hr0 := hr (r, i) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    set σ' := Op.sem low (.rd r 99 98) (Op.sem low (.set 98 (i : ℤ)) σ) with hσ'
    have e1 : ∀ x, x ≠ r → x ≠ 98 → σ' 1 x = σ 1 x := fun x h1 h2 => by
      simp [hσ', Op.sem, vupd_apply, h1, h2]
    have e2 : σ' 1 r = σ PF i := by
      simp [hσ', Op.sem, vupd_apply, h99, hPF]
    have e3 : ∀ t j, t ≠ 1 → σ' t j = σ t j := fun t j ht => by
      simp [hσ', Op.sem, vupd_apply, ht]
    have hrun : runOps low (ldOps ((r, i) :: l)) σ = runOps low (ldOps l) σ' := rfl
    obtain ⟨i1, i2, i3⟩ := ld_run PF hPF l σ' (by rw [e1 99 (by omega) (by omega), h99])
      (fun p hp => hr p (List.mem_cons_of_mem _ hp)) hnd.2
    refine ⟨fun p hp => ?_, fun x hx1 hx2 => ?_, fun t j ht => ?_⟩
    · rw [hrun]
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [i2 _ (by omega) hnd.1, e2]
      · rw [i1 p hp, e3 _ _ hPF]
    · simp only [List.map_cons, List.mem_cons, not_or] at hx2
      rw [hrun, i2 x hx1 hx2.2, e1 x hx2.1 hx1]
    · rw [hrun, i3 t j ht, e3 t j ht]

theorem ld_ok (PF V : ℕ) (hPF : PF ≠ 1) (hPFK : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hPV : PF ≤ V) : ∀ (l : List (ℕ × ℕ)) (σ : St), σ 1 99 = PF →
    (∀ p ∈ l, p.1 ≠ 99 ∧ p.1 ≠ 98) → (∀ p ∈ l, p.2 ≤ V ∧ |σ PF p.2| ≤ V) →
    okOps K Wb low (ldOps l) σ
  | [], _, _, _, _ => trivial
  | (r, i) :: l, σ, h99, hr, hb => by
    have hr0 := hr (r, i) List.mem_cons_self
    have hb0 := hb (r, i) List.mem_cons_self
    show (Op.set 98 (i : ℤ)).ok K Wb low σ ∧ (Op.rd r 99 98).ok K Wb low _ ∧ okOps K Wb low _ _
    refine ⟨?_, ?_, ?_⟩
    · exact wlV hVW (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb0.1)
    · have q98 : (Op.sem low (.set 98 (i : ℤ)) σ) 1 98 = i := by simp [Op.sem, vupd_apply]
      have q99 : (Op.sem low (.set 98 (i : ℤ)) σ) 1 99 = PF := by simp [Op.sem, vupd_apply, h99]
      have qPF : (Op.sem low (.set 98 (i : ℤ)) σ) PF i = σ PF i := by simp [Op.sem, vupd_apply, hPF]
      simp only [Op.ok, q98, q99, Int.toNat_natCast, qPF]
      refine ⟨by omega, by omega, by omega, wlV hVW (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hPV),
        wlV hVW (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hb0.1), hb0.2 |> wlV hVW⟩
    · apply ld_ok PF V hPF hPFK hVW hPV l
      · simp [Op.sem, vupd_apply, hr0.1.symm, h99]
      · exact fun p hp => hr p (List.mem_cons_of_mem _ hp)
      · intro p hp
        refine ⟨(hb p (List.mem_cons_of_mem _ hp)).1, ?_⟩
        simp only [Op.sem, vupd_apply, h99, Int.toNat_natCast, hPF, false_and, if_false]
        exact (hb p (List.mem_cons_of_mem _ hp)).2

theorem st_run (PF : ℕ) (hPF : PF ≠ 1) : ∀ (l : List (ℕ × ℕ)) (σ : St), σ 1 99 = PF →
    (∀ p ∈ l, p.1 ≠ 98) → (l.map Prod.snd).Nodup →
    (∀ p ∈ l, runOps low (stOps l) σ PF p.2 = σ 1 p.1) ∧
    (∀ i, i ∉ l.map Prod.snd → runOps low (stOps l) σ PF i = σ PF i) ∧
    (∀ t i, t ≠ 1 → t ≠ PF → runOps low (stOps l) σ t i = σ t i) ∧
    (∀ r, r ≠ 98 → runOps low (stOps l) σ 1 r = σ 1 r)
  | [], σ, _, _, _ => ⟨by simp, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | (r, i) :: l, σ, h99, hr, hnd => by
    have hr0 := hr (r, i) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    set σ' := Op.sem low (.wr 99 98 r) (Op.sem low (.set 98 (i : ℤ)) σ) with hσ'
    have hPF' : (1 : ℕ) ≠ PF := Ne.symm hPF
    have e1 : ∀ x, x ≠ 98 → σ' 1 x = σ 1 x := fun x h1 => by
      simp [hσ', Op.sem, vupd_apply, h1, h99, hPF']
    have e2 : σ' PF i = σ 1 r := by
      simp [hσ', Op.sem, vupd_apply, h99, hr0, hPF]
    have e3 : ∀ j, j ≠ i → σ' PF j = σ PF j := fun j hj => by
      simp [hσ', Op.sem, vupd_apply, h99, hj, hPF]
    have e4 : ∀ t j, t ≠ 1 → t ≠ PF → σ' t j = σ t j := fun t j ht ht' => by
      simp [hσ', Op.sem, vupd_apply, ht, ht', h99]
    have hrun : runOps low (stOps ((r, i) :: l)) σ = runOps low (stOps l) σ' := rfl
    obtain ⟨i1, i2, i3, i4⟩ := st_run PF hPF l σ' (by rw [e1 99 (by omega), h99])
      (fun p hp => hr p (List.mem_cons_of_mem _ hp)) hnd.2
    refine ⟨fun p hp => ?_, fun j hj => ?_, fun t j ht ht' => ?_, fun x hx => ?_⟩
    · rw [hrun]
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [i2 _ hnd.1, e2]
      · rw [i1 p hp, e1 _ (hr p (List.mem_cons_of_mem _ hp))]
    · simp only [List.map_cons, List.mem_cons, not_or] at hj
      rw [hrun, i2 j hj.2, e3 j hj.1]
    · rw [hrun, i3 t j ht ht', e4 t j ht ht']
    · rw [hrun, i4 x hx, e1 x hx]

theorem st_ok (PF V : ℕ) (hPF : PF ≠ 1) (hPFK : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hPV : PF ≤ V) : ∀ (l : List (ℕ × ℕ)) (σ : St), σ 1 99 = PF →
    (∀ p ∈ l, p.1 ≠ 98) → (∀ p ∈ l, p.2 ≤ V ∧ |σ 1 p.1| ≤ V) →
    okOps K Wb low (stOps l) σ
  | [], _, _, _, _ => trivial
  | (r, i) :: l, σ, h99, hr, hb => by
    have hr0 := hr (r, i) List.mem_cons_self
    have hb0 := hb (r, i) List.mem_cons_self
    have hPF' : (1 : ℕ) ≠ PF := Ne.symm hPF
    show (Op.set 98 (i : ℤ)).ok K Wb low σ ∧ (Op.wr 99 98 r).ok K Wb low _ ∧ okOps K Wb low _ _
    refine ⟨?_, ?_, ?_⟩
    · exact wlV hVW (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb0.1)
    · have q98 : (Op.sem low (.set 98 (i : ℤ)) σ) 1 98 = i := by simp [Op.sem, vupd_apply]
      have q99 : (Op.sem low (.set 98 (i : ℤ)) σ) 1 99 = PF := by simp [Op.sem, vupd_apply, h99]
      have qr : (Op.sem low (.set 98 (i : ℤ)) σ) 1 r = σ 1 r := by simp [Op.sem, vupd_apply, hr0]
      simp only [Op.ok, q98, q99, qr]
      refine ⟨by omega, by omega, by omega, wlV hVW (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hPV),
        wlV hVW (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hb0.1), hb0.2 |> wlV hVW⟩
    · apply st_ok PF V hPF hPFK hVW hPV l
      · simp [Op.sem, vupd_apply, h99, hPF']
      · exact fun p hp => hr p (List.mem_cons_of_mem _ hp)
      · intro p hp
        refine ⟨(hb p (List.mem_cons_of_mem _ hp)).1, ?_⟩
        have := hr p (List.mem_cons_of_mem _ hp)
        have e : (Op.sem low (.wr 99 98 r) (Op.sem low (.set 98 (i : ℤ)) σ)) 1 p.1 = σ 1 p.1 := by
          simp [Op.sem, vupd_apply, h99, hPF', this]
        rw [e]; exact (hb p (List.mem_cons_of_mem _ hp)).2

theorem Sem_ld (PF V : ℕ) (l : List (ℕ × ℕ)) (σ : St) (R : St → Prop) (c : ℝ)
    (hPF : PF ≠ 1) (hPFK : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : σ 1 99 = PF) (hr : ∀ p ∈ l, p.1 < 98) (hnd : (l.map Prod.fst).Nodup)
    (hb : ∀ p ∈ l, p.2 ≤ V ∧ |σ PF p.2| ≤ V) (hc : (2 * l.length : ℝ) * U K Wb ≤ c)
    (hR : ∀ y, (∀ p ∈ l, y 1 p.1 = σ PF p.2) →
      (∀ r, r ≠ 98 → r ∉ l.map Prod.fst → y 1 r = σ 1 r) → (∀ t i, t ≠ 1 → y t i = σ t i) → R y) :
    Sem K Wb low (.ops (ldOps l)) σ R c := by
  have hr' : ∀ p ∈ l, p.1 ≠ 99 ∧ p.1 ≠ 98 := fun p hp => by have := hr p hp; omega
  obtain ⟨a, b, d⟩ := ld_run (low := low) PF hPF l σ h99 hr' hnd
  refine ⟨ldOps_regs l (fun p hp => by have := hr p hp; omega),
    ld_ok PF V hPF hPFK hVW hPV l σ h99 hr' hb, hR _ a b d, ?_⟩
  rw [ldOps_length]; push_cast; exact hc

theorem Sem_st (PF V : ℕ) (l : List (ℕ × ℕ)) (σ : St) (R : St → Prop) (c : ℝ)
    (hPF : PF ≠ 1) (hPFK : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : σ 1 99 = PF) (hr : ∀ p ∈ l, p.1 < 98) (hnd : (l.map Prod.snd).Nodup)
    (hb : ∀ p ∈ l, p.2 ≤ V ∧ |σ 1 p.1| ≤ V) (hc : (2 * l.length : ℝ) * U K Wb ≤ c)
    (hR : ∀ y, (∀ p ∈ l, y PF p.2 = σ 1 p.1) → (∀ i, i ∉ l.map Prod.snd → y PF i = σ PF i) →
      (∀ t i, t ≠ 1 → t ≠ PF → y t i = σ t i) → (∀ r, r ≠ 98 → y 1 r = σ 1 r) → R y) :
    Sem K Wb low (.ops (stOps l)) σ R c := by
  have hr' : ∀ p ∈ l, p.1 ≠ 98 := fun p hp => by have := hr p hp; omega
  obtain ⟨a, b, d, e⟩ := st_run (low := low) PF hPF l σ h99 hr' hnd
  refine ⟨stOps_regs l (fun p hp => by have := hr p hp; omega),
    st_ok PF V hPF hPFK hVW hPV l σ h99 hr' hb, hR _ a b d e, ?_⟩
  rw [stOps_length]; push_cast; exact hc

def setOps (l : List (ℕ × ℤ)) : List Op := l.map fun p => .set p.1 p.2

theorem okOps_append (a b : List Op) (σ : St) :
    okOps K Wb low (a ++ b) σ ↔ okOps K Wb low a σ ∧ okOps K Wb low b (runOps low a σ) := by
  induction a generalizing σ with
  | nil => simp [okOps, runOps]
  | cons o os ih => simp only [List.cons_append, okOps, runOps, ih, and_assoc]

theorem set_run : ∀ (l : List (ℕ × ℤ)) (σ : St), (l.map Prod.fst).Nodup →
    (∀ p ∈ l, runOps low (setOps l) σ 1 p.1 = p.2) ∧
    (∀ r, r ∉ l.map Prod.fst → runOps low (setOps l) σ 1 r = σ 1 r) ∧
    (∀ t i, t ≠ 1 → runOps low (setOps l) σ t i = σ t i)
  | [], σ, _ => ⟨by simp, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | (r, v) :: l, σ, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrun : runOps low (setOps ((r, v) :: l)) σ = runOps low (setOps l) (vupd σ 1 r v) := rfl
    obtain ⟨i1, i2, i3⟩ := set_run l (vupd σ 1 r v) hnd.2
    refine ⟨fun p hp => ?_, fun x hx => ?_, fun t j ht => ?_⟩
    · rw [hrun]
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [i2 _ hnd.1]; simp [vupd_apply]
      · rw [i1 p hp]
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [hrun, i2 x hx.2]; simp [vupd_apply, hx.1]
    · rw [hrun, i3 t j ht]; simp [vupd_apply, ht]

theorem set_ok (V : ℕ) (hVW : wordLen (V : ℤ) ≤ Wb) : ∀ (l : List (ℕ × ℤ)) (σ : St),
    (∀ p ∈ l, |p.2| ≤ V) → okOps K Wb low (setOps l) σ
  | [], _, _ => trivial
  | (r, v) :: l, σ, hb => ⟨wlV hVW (hb _ List.mem_cons_self),
      set_ok V hVW l _ fun p hp => hb p (List.mem_cons_of_mem _ hp)⟩

theorem Sem_sl (PF V : ℕ) (S : List (ℕ × ℤ)) (l : List (ℕ × ℕ)) (σ : St) (R : St → Prop) (c : ℝ)
    (hPF : PF ≠ 1) (hPFK : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : σ 1 99 = PF) (hS : ∀ p ∈ S, p.1 < 98) (hr : ∀ p ∈ l, p.1 < 98)
    (hnd : (S.map Prod.fst ++ l.map Prod.fst).Nodup)
    (hSb : ∀ p ∈ S, |p.2| ≤ V)
    (hb : ∀ p ∈ l, p.2 ≤ V ∧ |σ PF p.2| ≤ V) (hc : ((S.length + 2 * l.length : ℕ) : ℝ) * U K Wb ≤ c)
    (hR : ∀ y, (∀ p ∈ S, y 1 p.1 = p.2) → (∀ p ∈ l, y 1 p.1 = σ PF p.2) →
      (∀ r, r ≠ 98 → r ∉ S.map Prod.fst → r ∉ l.map Prod.fst → y 1 r = σ 1 r) →
      (∀ t i, t ≠ 1 → y t i = σ t i) → R y) :
    Sem K Wb low (.ops (setOps S ++ ldOps l)) σ R c := by
  have hr' : ∀ p ∈ l, p.1 ≠ 99 ∧ p.1 ≠ 98 := fun p hp => by have := hr p hp; omega
  have hnd1 := (List.nodup_append.mp hnd).1
  have hnd2 := (List.nodup_append.mp hnd).2.1
  have hdis := (List.nodup_append.mp hnd).2.2
  obtain ⟨s1, s2, s3⟩ := set_run (low := low) S σ hnd1
  set σ' := runOps low (setOps S) σ with hσ'
  have h99' : σ' 1 99 = PF := by
    rw [s2 99 (fun h => by obtain ⟨p, hp, e⟩ := List.mem_map.mp h; have := hS p hp; omega), h99]
  have hPFe : ∀ i, σ' PF i = σ PF i := fun i => s3 PF i hPF
  obtain ⟨a, b, d⟩ := ld_run (low := low) PF hPF l σ' h99' hr' hnd2
  refine ⟨fun o ho => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho; simp [Op.regs]; have := hS p hp; omega
    · exact ldOps_regs l (fun p hp => by have := hr p hp; omega) o ho
  · rw [okOps_append]
    exact ⟨set_ok V hVW S σ hSb, ld_ok PF V hPF hPFK hVW hPV l σ' h99' hr'
      (fun p hp => by rw [hPFe]; exact hb p hp)⟩
  · rw [runOps_append]
    refine hR _ (fun p hp => ?_) (fun p hp => by rw [a p hp, hPFe]) (fun r h1 h2 h3 => ?_)
      (fun t i ht => by rw [d t i ht, s3 t i ht])
    · have hpn : p.1 ∉ l.map Prod.fst := fun h => hdis _ (List.mem_map_of_mem hp) _ h rfl
      rw [b _ (by have := hS p hp; omega) hpn, s1 p hp]
    · rw [b r h1 h3, s2 r h2]
  · simp only [List.length_append, ldOps_length, setOps, List.length_map]; exact hc

end LS
end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def pw3S : Stm := Stm.forS 5 6 11 (.ops [.mul 3 3 13])

section PW3
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem_pw3 (e V : ℕ) (σ : St) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 3 ^ (e + 1) + e + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h13 : σ 1 13 = 3) (h5 : σ 1 5 = 0) (h6 : σ 1 6 = e) (h3 : σ 1 3 = 1) :
    Sem K Wb low pw3S σ (fun y => y 1 3 = ((3 ^ e : ℕ) : ℤ) ∧ (∀ t i, t ≠ 1 → y t i = σ t i) ∧
      (∀ r, r ∉ [3, 5, 6] → y 1 r = σ 1 r))
      ((e + 1) * (1 * U K Wb + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hE : e + 2 ≤ V := by have h2 : 0 ≤ 3 ^ (e + 1) := Nat.zero_le _; linarith
  let J : ℕ → St → Prop := fun k x => x 1 3 = ((3 ^ k : ℕ) : ℤ) ∧
    (∀ t i, t ≠ 1 → x t i = σ t i) ∧ (∀ r, r ∉ [3, 5, 6] → x 1 r = σ 1 r)
  refine Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.ops [.mul 3 3 13]) e 0 le_rfl J (1 * U K Wb) (by positivity) σ _
    ?hJ ⟨by rw [h3]; simp, fun _ _ _ => rfl, fun _ _ => rfl⟩ h6 h5 h11
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega)) ?hbody ?hexit
  case hJ =>
    rintro k x v w ⟨j1, j2, j3⟩
    refine ⟨by simp [vupd_apply, j1], fun t i ht => by simp [vupd_apply, ht, j2 t i ht],
      fun r hr => ?_⟩
    have a1 : r ≠ 6 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 5 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j3 r hr
  case hexit => rintro x hx - - -; exact hx
  case hbody =>
    rintro k x hk ⟨j1, j2, j3⟩ hri hrc hone
    have r12 : x 1 13 = 3 := by rw [j3 13 (by decide), h13]
    have hpk : 3 ^ k ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hkV : 3 ^ k ≤ V := by omega
    refine ⟨by simp [Op.regs], ⟨⟨hb _ (by rw [j1, abs_of_nonneg (by positivity)]; exact_mod_cast hkV),
      hb _ (by rw [r12]; rw [abs_le]; constructor <;> omega)⟩, trivial⟩, ?_, by norm_num⟩
    simp only [runOps, Op.sem]
    refine ⟨⟨by simp [vupd_apply, j1, r12, pow_succ], fun t i ht => by simp [vupd_apply, ht, j2 t i ht],
      fun r hr => ?_⟩, by simp [vupd_apply], by simp [vupd_apply], by simp [vupd_apply, hone]⟩
    have a1 : r ≠ 3 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1]; exact j3 r hr

end PW3

theorem outputOf_single (qm : ℕ → ℤ) (v : ℤ) (h : outputOf ⟨0, qm, 0, 0⟩ = [v]) : qm 1 = v := by
  unfold outputOf at h
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_range, List.length_singleton] at hl
  have h0 := congrArg (fun l => l.getD 0 0) h
  simp only at h0
  rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, List.getElem_range] at h0
  simpa using h0

theorem binEnt_le_one (t : ℝ) : binEntropy t ≤ 1 := by
  have h : binEntropy t = Real.binEntropy t / Real.log 2 := by
    unfold binEntropy hgen xlog2 Real.binEntropy; simp [Real.logb]; ring
  rw [h, div_le_one (Real.log_pos one_lt_two)]; exact Real.binEntropy_le_log_two

theorem splitPoint_le_real (N : ℕ) (l r s : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (splitPoint N l r s : ℝ) ≤ (N : ℝ) * 4 / 6 := by
  have hb : binEntropy s ≤ 1 := binEnt_le_one s
  have hN : (0 : ℝ) ≤ N := by positivity
  have hX : 1 + binEntropy s + s - 2 * (l - r) * (1 - s) ≤ 4 := by nlinarith
  have key : ∀ y : ℝ, y ≤ (N : ℝ) * 4 / 12 → ((2 * ⌊y⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * 4 / 6 := by
    intro y hy; push_cast
    rcases le_or_gt 0 y with h | h
    · have := Nat.floor_le h; linarith
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; simp; positivity
  unfold splitPoint
  apply key
  nlinarith [mul_nonneg hN (sub_nonneg.mpr hX)]

theorem attSplit_le (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2) (n w : ℕ)
    (hw : w ≤ padLen n / 6) : padLen n / 3 + attSplit l r n w ≤ padLen n := by
  have h6 : padLen n = 6 * ((n + 5) / 6) := rfl
  set N := padLen n with hN
  have hs0 : (0 : ℝ) ≤ density N w := by unfold density; positivity
  have hs1 : density N w ≤ 1 := by
    unfold density
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h]; simp
    · rw [div_le_one (by exact_mod_cast h)]
      have : 3 * w ≤ N := by omega
      exact_mod_cast this
  have := splitPoint_le_real N l r (density N w) (by exact_mod_cast hl) (by exact_mod_cast hr)
    (by have := (Rat.cast_le (K := ℝ)).mpr hlr; push_cast at this; linarith) hs0 hs1
  have h' : (attSplit l r n w : ℝ) ≤ (N : ℝ) * 4 / 6 := this
  have h'' : 6 * attSplit l r n w ≤ N * 4 := by
    have : (6 * attSplit l r n w : ℝ) ≤ (N * 4 : ℝ) := by linarith
    exact_mod_cast this
  omega

end VM
end SubsetSumPartialMatch.SubsetSum


