-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_ne_zero_aeval_mulVec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:05:19.204147+00:00
-- url     : https://prove2.me/submissions/89abc25a-b0f6-43a8-a5c1-3c1b28ada323

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_f1.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.CyclicVector
namespace GlobalTheory.CompanionTheory.TorusCh.CyclicVector
theorem _root_.solution {K : Type} [Field K] {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) K) (p : K[X]) (hp : Irreducible p) (hd : p ∣ γ.charpoly) :
    ∃ w : Fin n → K, w ≠ 0 ∧ aeval γ p *ᵥ w = 0 := by
  classical
  apply Matrix.exists_mulVec_eq_zero_iff.2
  have : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let f := (Algebra.ofId K L).mapMatrix (m := Fin n)
  let M' : Matrix (Fin n) (Fin n) L := γ.map (algebraMap K L)
  have hf : f (aeval γ p) = aeval M' p := (Polynomial.aeval_algHom_apply f γ p).symm
  have hroot : M'.charpoly.IsRoot (AdjoinRoot.root p) := by
    rw [Matrix.charpoly_map, IsRoot.def, eval_map, ← aeval_def,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd
  have hs : AdjoinRoot.root p ∈ spectrum L M' := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
  have h2 := spectrum.subset_polynomial_aeval M' (p.map (algebraMap K L)) ⟨_, hs, rfl⟩
  rw [aeval_map_algebraMap] at h2
  have h0 : eval (AdjoinRoot.root p) (p.map (algebraMap K L)) = 0 := by
    rw [eval_map, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  beta_reduce at h2
  rw [h0, spectrum.zero_mem_iff] at h2
  have h3 : (aeval M' p).det = 0 := by
    by_contra hne
    exact h2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
  have h4 : (algebraMap K L) (aeval γ p).det = 0 := by
    rw [RingHom.map_det, ← h3, ← hf]
    rfl
  exact (map_eq_zero_iff _ (algebraMap K L).injective).1 h4
end GlobalTheory.CompanionTheory.TorusCh.CyclicVector
