-- Prove2me | solution 1 for GlobalTheory.exists_represent_mod_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:16.198348+00:00
-- url     : https://prove2.me/submissions/2fc343bd-18b6-40cf-ada1-5b681765ebb3

import Mathlib
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers
import Theorems.hex_9a.hex_2a.Thm_GlobalTheory_dvd_functional_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R ι : Type*} [CommRing R] [Fintype ι]
    (b : Module.Basis ι ℤ R) (N : ℕ) (hN : 0 < N) (T : R →+ ℤ)
    (hT : ∀ c : R, (∀ d : R, (N : ℤ) ∣ T (c * d)) → ∃ y : R, c = N • y) (f : R →+ ℤ) :
    ∃ x : R, ∀ c : R, (N : ℤ) ∣ f c - T (c * x) := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  let M : Matrix ι ι (ZMod N) := fun k l => ((T (b k * b l) : ℤ) : ZMod N)
  have key : ∀ (w : ι → ℤ) (k : ι),
      ((T (b k * ∑ l, w l • b l) : ℤ) : ZMod N) = M.mulVec (fun l => (w l : ZMod N)) k := by
    intro w k
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_zsmul, smul_eq_mul, Matrix.mulVec,
      dotProduct, M]
    push_cast
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have lift : ∀ v : ι → ZMod N, ∃ w : ι → ℤ, (fun l => (w l : ZMod N)) = v := fun v =>
    ⟨fun l => (ZMod.intCast_surjective (v l)).choose,
      funext fun l => (ZMod.intCast_surjective (v l)).choose_spec⟩
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨w, rfl⟩ := lift v
    have h1 : ∀ d : R, (N : ℤ) ∣ T ((∑ l, w l • b l) * d) := by
      intro d
      refine dvd_functional_of_basis b N
        (T.comp (AddMonoidHom.mulLeft (∑ l, w l • b l))) (fun k => ?_) d
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := key w k
      rw [mul_comm] at this
      change ((T ((∑ l, w l • b l) * b k) : ℤ) : ZMod N) = 0
      rw [this]
      exact congrFun hv k
    obtain ⟨y, hy⟩ := hT _ h1
    funext l
    have h2 : w l = N * b.repr y l := by
      have := congrArg (fun z => b.repr z l) hy
      simp only [map_sum, map_zsmul, map_nsmul, Module.Basis.repr_self] at this
      simpa [Finsupp.single_apply] using this
    simp [h2]
  have hsurj : Function.Surjective M.mulVecLin := Finite.surjective_of_injective hinj
  obtain ⟨v, hv⟩ := hsurj (fun k => ((f (b k) : ℤ) : ZMod N))
  obtain ⟨w, rfl⟩ := lift v
  refine ⟨∑ l, w l • b l, fun c => ?_⟩
  refine dvd_functional_of_basis b N
    (f - T.comp (AddMonoidHom.mulRight (∑ l, w l • b l))) (fun k => ?_) c
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((f (b k) - T (b k * ∑ l, w l • b l) : ℤ) : ZMod N) = 0
  rw [Int.cast_sub, key, sub_eq_zero]
  exact (congrFun hv k).symm
end GlobalTheory
