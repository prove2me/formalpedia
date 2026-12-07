-- Prove2me | solution 1 for UniformSubpower.Supplied.lemma_8_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:06:25.408845+00:00
-- url     : https://prove2.me/submissions/4459938f-e26f-4a15-a949-22d396222b98

import Mathlib
import Definitions.hex_db.hex_85.Def_UniformSubpower_Supplied_SparseCentral

set_option autoImplicit false

namespace UniformSubpower.Supplied

namespace CentralSetting

variable {M : ℕ} {L Q : Fin M → Type} [∀ v, AddCommGroup (L v)] [∀ v, Fintype (L v)]
  [∀ v, Fintype (Q v)]

theorem us82_m_apply (S : CentralSetting M L Q) (x y z : RowTuple M L Q)
    (hxy : ∀ v, (x v).2 = (y v).2) (v : Fin M) :
    S.m x y z v = ((x v).1 - (y v).1 + (z v).1, (z v).2) := by
  have h := (S.m_maltsev v ((0 : L v), (y v).2) ((0 : L v), (z v).2)).2
  simp only [sub_self, zero_add, Prod.mk.injEq] at h
  simp only [m, hxy v, h.1, add_zero, h.2]

theorem us82_g1 {G : Type} [AddCommGroup G] (a b c : G) : (a - b) + (c - b) = (a - b + c) - b := by
  abel
theorem us82_g2 {G : Type} [AddCommGroup G] (a b : G) : -(a - b) = (b - a + b) - b := by
  abel
theorem us82_g3 {G : Type} [AddCommGroup G] (a b c : G) : a - b = (a - b + c) - c := by
  abel
theorem us82_g4 {G : Type} [AddCommGroup G] (a b c : G) : c + (a - b) = a - b + c := by
  abel

theorem us82_mem_m (S : CentralSetting M L Q) {x y z : RowTuple M L Q}
    (hx : x ∈ S.T) (hy : y ∈ S.T) (hz : z ∈ S.T) : S.m x y z ∈ S.T :=
  InT.mal x y z hx hy hz

end CentralSetting

end UniformSubpower.Supplied

open UniformSubpower.Supplied UniformSubpower.Supplied.CentralSetting in
/-- Lemma 8.2 (Gkantzounis, p. 23): one subgroup for all occupied fibres. In the sparse central
setting of §8 there is a subgroup `H_T ≤ ∏_v L_v` such that every occupied fibre
`{x ∈ T : π(x) = π(t)}` (`t ∈ T`) is the coset `t + H_T`. -/
theorem solution {M : ℕ} {L Q : Fin M → Type} [∀ v, AddCommGroup (L v)]
    [∀ v, Fintype (L v)] [∀ v, Fintype (Q v)] (S : CentralSetting M L Q) :
    ∃ HT : AddSubgroup ((v : Fin M) → L v), ∀ t ∈ S.T,
      {x | x ∈ S.T ∧ S.pi x = S.pi t} = {x | ∃ d ∈ HT, x = S.translate t d} := by
  obtain ⟨h0, hh0⟩ := S.H_nonempty
  set t0 : RowTuple M L Q := h0
  have ht0 : t0 ∈ S.T := InT.gen hh0
  let HT : AddSubgroup ((v : Fin M) → L v) :=
    { carrier := {d | ∃ y ∈ S.T, S.pi y = S.pi t0 ∧ ∀ v, d v = (y v).1 - (t0 v).1}
      zero_mem' := ⟨t0, ht0, rfl, fun v => by simp⟩
      add_mem' := by
        rintro d1 d2 ⟨y1, hy1, hp1, hd1⟩ ⟨y2, hy2, hp2, hd2⟩
        have hq : ∀ v, (y1 v).2 = (t0 v).2 := fun v => congrFun hp1 v
        refine ⟨S.m y1 t0 y2, us82_mem_m S hy1 ht0 hy2, ?_, fun v => ?_⟩
        · funext v
          simp only [pi, us82_m_apply S y1 t0 y2 hq v]
          exact congrFun hp2 v
        · rw [Pi.add_apply, hd1, hd2, us82_m_apply S y1 t0 y2 hq v]
          exact us82_g1 _ _ _
      neg_mem' := by
        rintro d ⟨y, hy, hp, hd⟩
        have hq : ∀ v, (t0 v).2 = (y v).2 := fun v => (congrFun hp v).symm
        refine ⟨S.m t0 y t0, us82_mem_m S ht0 hy ht0, ?_, fun v => ?_⟩
        · funext v
          simp only [pi, us82_m_apply S t0 y t0 hq v]
        · rw [Pi.neg_apply, hd, us82_m_apply S t0 y t0 hq v]
          exact us82_g2 _ _ }
  refine ⟨HT, fun t ht => ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    have hq : ∀ v, (x v).2 = (t v).2 := fun v => congrFun hp v
    refine ⟨fun v => (x v).1 - (t v).1, ⟨S.m x t t0, us82_mem_m S hx ht ht0, ?_, fun v => ?_⟩, ?_⟩
    · funext v
      simp only [pi, us82_m_apply S x t t0 hq v]
    · show (x v).1 - (t v).1 = (S.m x t t0 v).1 - (t0 v).1
      rw [us82_m_apply S x t t0 hq v]
      exact us82_g3 _ _ _
    · funext v
      simp only [CentralSetting.translate]
      rw [← hq v]
      ext <;> simp
  · rintro ⟨d, ⟨y, hy, hp, hd⟩, rfl⟩
    have hq : ∀ v, (y v).2 = (t0 v).2 := fun v => congrFun hp v
    have heq : S.translate t d = S.m y t0 t := by
      funext v
      rw [us82_m_apply S y t0 t hq v]
      simp only [CentralSetting.translate, hd v]
      ext
      · exact us82_g4 _ _ _
      · rfl
    refine ⟨heq ▸ us82_mem_m S hy ht0 ht, ?_⟩
    funext v
    rfl

#print axioms solution
