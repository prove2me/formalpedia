-- Prove2me | Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
-- name    : GroundTheory_PAdicHodge_ExtRobbaGamma
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T19:41:55.660036+00:00
-- url     : https://prove2.me/theorems/75c44e38-f488-554b-90ae-8c5e2c1ba2a9
-- title:
--   Ext Robba Gamma
-- statement:
--   Definitions and structural lemmas for Ext Robba Gamma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_0c.hex_a3.Thm_GroundTheory_PAdicHodge_comp_cohenMap_of_residue
import Theorems.hex_76.hex_4e.Thm_GroundTheory_PAdicHodge_ramIdx_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
section WittInt
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
def wittInt : Subring (WittVector p L) := (WittVector.map (normInteger L).subtype).range
variable [CharP L p] [PerfectRing L p]
end WittInt
section Gamma
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
set_option linter.unusedVariables false in

def WittOver (ι : ResidueField (normInteger K) →+* L) : Type _ := WittVector p L
variable (ι : ResidueField (normInteger K) →+* L)
instance : CommRing (WittOver p ι) := inferInstanceAs (CommRing (WittVector p L))
instance : Algebra (WittVector p (ResidueField (normInteger K))) (WittOver p ι) :=
  (WittVector.map ι).toAlgebra
def WittOver.equiv : WittOver p ι ≃+* WittVector p L := RingEquiv.refl _
theorem algebraMap_wittOver (w : WittVector p (ResidueField (normInteger K))) :
    WittOver.equiv p ι (algebraMap _ (WittOver p ι) w) = WittVector.map ι w := rfl
abbrev Gamma := WittOver p ι ⊗[WittVector p (ResidueField (normInteger K))] normInteger K
def gammaOfInt : normInteger K →+* Gamma p ι :=
  (Algebra.TensorProduct.includeRight :
    normInteger K →ₐ[WittVector p (ResidueField (normInteger K))] Gamma p ι).toRingHom
@[simp]
theorem gammaOfInt_apply (o : normInteger K) : gammaOfInt p ι o = 1 ⊗ₜ o := rfl
instance gammaAlgebraInt : Algebra (normInteger K) (Gamma p ι) := (gammaOfInt p ι).toAlgebra
def gammaPi (ϖ : normInteger K) : Gamma p ι := 1 ⊗ₜ ϖ
abbrev redAlgebra : Algebra (WittVector p (ResidueField (normInteger K))) L :=
  (ι.comp WittVector.constantCoeff).toAlgebra
def gammaRed : Gamma p ι →+* L :=
  letI := redAlgebra p ι
  (Algebra.TensorProduct.lift
    ({ toRingHom := WittVector.constantCoeff.comp (WittOver.equiv p ι).toRingHom
       commutes' := fun r => by
        change (WittVector.map ι r).coeff 0 = ι (r.coeff 0)
        rw [WittVector.map_coeff] } : WittOver p ι →ₐ[WittVector p (ResidueField (normInteger K))] L)
    ({ toRingHom := ι.comp (residue (normInteger K))
       commutes' := fun r => by
        change ι (residue _ (cohenMap K p r)) = ι (r.coeff 0)
        rw [residue_cohenMap] } : normInteger K →ₐ[WittVector p (ResidueField (normInteger K))] L)
    (fun _ _ => Commute.all _ _)).toRingHom
@[simp]
theorem gammaRed_tmul (w : WittOver p ι) (o : normInteger K) :
    gammaRed p ι (w ⊗ₜ o) = (WittOver.equiv p ι w).coeff 0 * ι (residue _ o) := by
  let _ := redAlgebra p ι
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
def wittOverInt : Subring (WittOver p ι) := (wittInt p).comap (WittOver.equiv p ι).toRingHom
def gammaInt : Subring (Gamma p ι) :=
  Subring.closure {x | ∃ w ∈ wittOverInt p ι, ∃ o : normInteger K, x = w ⊗ₜ o}
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
def gammaBasis : Module.Basis (Fin (ramIdx p hϖ)) (WittOver p ι) (Gamma p ι) :=
  Algebra.TensorProduct.basis (WittOver p ι) (cohenBasis p hϖ)
@[simp]
theorem gammaBasis_apply (j : Fin (ramIdx p hϖ)) : gammaBasis p ι hϖ j = 1 ⊗ₜ (ϖ ^ (j : ℕ)) := by
  simp [gammaBasis]
def fin0 : Fin (ramIdx p hϖ) := ⟨0, ramIdx_pos p hϖ⟩
end Gamma
section Frobenius
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
def wittOverFrob (a : ℕ) : WittOver p ι →+* WittOver p ι :=
  (WittOver.equiv p ι).symm.toRingHom.comp
    ((WittVector.map (iterateFrobenius L p a)).comp (WittOver.equiv p ι).toRingHom)
theorem wittOverFrob_coeff (a : ℕ) (w : WittOver p ι) (n : ℕ) :
    (WittOver.equiv p ι (wittOverFrob p ι a w)).coeff n = (WittOver.equiv p ι w).coeff n ^ p ^ a := by
  change (WittVector.map (iterateFrobenius L p a) (WittOver.equiv p ι w)).coeff n = _
  rw [WittVector.map_coeff, iterateFrobenius_def]
set_option linter.unusedVariables false in

def TwistedGamma (a : ℕ) : Type _ := Gamma p ι
instance (a : ℕ) : CommRing (TwistedGamma p ι a) := inferInstanceAs (CommRing (Gamma p ι))
instance (a : ℕ) : Algebra (WittVector p (ResidueField (normInteger K))) (TwistedGamma p ι a) :=
  @RingHom.toAlgebra _ (TwistedGamma p ι a) _ _
    ((algebraMap (WittVector p (ResidueField (normInteger K))) (Gamma p ι)).comp
      (WittVector.map (iterateFrobenius (ResidueField (normInteger K)) p a)))
variable (a : ℕ) (σ : normInteger K →+* normInteger K)
def gammaPhiLeft : WittOver p ι →ₐ[WittVector p (ResidueField (normInteger K))] TwistedGamma p ι a where
  toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := WittVector p (ResidueField (normInteger K)))
    (A := WittOver p ι) (B := normInteger K)).comp (wittOverFrob p ι a)
  commutes' := fun c => by
    change wittOverFrob p ι a (algebraMap _ (WittOver p ι) c) ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] (1 : normInteger K) =
      algebraMap _ (Gamma p ι) (WittVector.map (iterateFrobenius _ p a) c)
    rw [Algebra.TensorProduct.algebraMap_apply]
    congr 1
    apply (WittOver.equiv p ι).injective
    ext n
    rw [wittOverFrob_coeff, algebraMap_wittOver, algebraMap_wittOver, WittVector.map_coeff,
      WittVector.map_coeff, WittVector.map_coeff, iterateFrobenius_def, map_pow]
def gammaPhiRight (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) :
    normInteger K →ₐ[WittVector p (ResidueField (normInteger K))] TwistedGamma p ι a where
  toRingHom := (gammaOfInt p ι).comp σ
  commutes' := fun c => by
    change (1 : WittOver p ι) ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] σ (cohenMap K p c) =
      algebraMap _ (Gamma p ι) (WittVector.map (iterateFrobenius _ p a) c)
    have := congrArg (fun f => f c) (comp_cohenMap_of_residue p σ a hσ)
    simp only [RingHom.comp_apply] at this
    rw [this, Algebra.TensorProduct.algebraMap_apply']
    rfl
def gammaPhi (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) : Gamma p ι →+* Gamma p ι :=
  (Algebra.TensorProduct.lift (gammaPhiLeft p ι a) (gammaPhiRight p ι a σ hσ)
    (fun _ _ => Commute.all _ _)).toRingHom
end Frobenius
end ExtRobba
end GroundTheory.PAdicHodge


