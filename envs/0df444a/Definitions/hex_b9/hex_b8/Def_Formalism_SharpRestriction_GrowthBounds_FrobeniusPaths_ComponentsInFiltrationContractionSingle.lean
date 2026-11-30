-- Prove2me | Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:00:20.706025+00:00
-- url     : https://prove2.me/theorems/b9b836dd-903d-4379-b340-8eea16733577
-- title:
--   Components In Filtration Contraction Single
-- statement:
--   Definitions and structural lemmas for Components In Filtration Contraction Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
open Classical in

def twistedMatrixSubstitution {R B : Type*} [CommRing R] [CommRing B] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι)
    (φ : R →+* B) (m m' : Matrix (Fin n) (Fin n) B) :
    MvPolynomial (ι × Fin n) R →+* MvPolynomial (ι × Fin n) B :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) fun v =>
    if v.1 ∈ S then
      (if LL.vec v.1 then ∑ b : Fin n, MvPolynomial.C (m b v.2) * X (v.1, b)
       else ∑ b : Fin n, MvPolynomial.C (m' v.2 b) * X (v.1, b))
    else X v
section basic
variable {R R' B B' : Type*} [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] {ι : Type*} {n : ℕ}
  (LL : Letters ι) (S : Set ι)
end basic
section coord
variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (n : ℕ)
theorem map_generic_matrix : (MvPolynomial.map φ).mapMatrix (genMat R n) = genMat R' n := by
  ext a b; simp [genMat]
def coordinateMap : GLCoord R n →+* GLCoord R' n :=
  IsLocalization.Away.lift (genMat R n).det
    (g := (algebraMap (MvPolynomial (Fin n × Fin n) R') (GLCoord R' n)).comp (MvPolynomial.map φ))
    (by rw [RingHom.comp_apply, RingHom.map_det, map_generic_matrix]
        exact IsLocalization.Away.algebraMap_isUnit _)
def laurentBaseChange : GLLaurent R n →+* GLLaurent R' n := AddMonoidAlgebra.mapRingHom ℤ (coordinateMap φ n)
end coord
def boundedDominantWeights {n : ℕ} [NeZero n] (th M : ℤ) : Set (Fin n → ℤ) := {mu | Dominant mu ∧ th ≤ mu (lastIdx n) ∧ mu 0 ≤ M}
section words
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
abbrev StandardWordIndex (n : ℕ) {N : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ) :=
  {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2}
def columnWord (R : Type*) [CommRing R] (x : StandardWordIndex n LL B) : MvPolynomial (Fin N × Fin n) R := Psi R x.1.1.mu x.1.2
def WordValuationBounds : Prop :=
  ∀ (N n : ℕ) [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ) (P : PPath n N LL B) (I : ℤ → Finset (Fin n))
    (i : Fin N), ((P.mu i.succ (lastIdx n) : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} (Psi ℤ P.mu I) ∧
      lam1S LL {j | j ≤ i} (Psi ℤ P.mu I) ≤ ((P.mu i.succ 0 : ℤ) : WithBot ℤ)
end words
section rank1
variable {n : ℕ} {P : Type*} [CommRing P]
def totalWedge (v : Fin n → P) : Module.End P (Finset (Fin n) → P) := ∑ m, v m • exteriorWedge P m
def totalContraction (u : Fin n → P) : Module.End P (Finset (Fin n) → P) := ∑ m, u m • exteriorContraction P m
def lambdaOperator (u v : Fin n → P) (θ : P) : Module.End P (Finset (Fin n) → P) := 1 + (θ - 1) • (totalWedge v * totalContraction u)
end rank1
section twist
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)
abbrev TwistedRing (N n : ℕ) := MvPolynomial (Fin N × Fin n) (GLLaurent ℤ n)
def twistColumnVector (N : ℕ) {n : ℕ} (jj : Fin n) (b : Fin n) : TwistedRing N n := C (gL ℤ n b jj)
def twistRowVector (N : ℕ) {n : ℕ} (jj : Fin n) (m : Fin n) : TwistedRing N n := C (gLinv ℤ n jj m)
def laurentPower (N n : ℕ) (k : ℤ) : TwistedRing N n := C (LaurentPolynomial.T k)
def columnLambdaOperator (N : ℕ) {n : ℕ} (jj : Fin n) (c : ℤ) : Module.End (TwistedRing N n) (Finset (Fin n) → TwistedRing N n) :=
  if 1 ≤ c then lambdaOperator (twistColumnVector N jj) (twistRowVector N jj) (laurentPower N n 1) else lambdaOperator (twistRowVector N jj) (twistColumnVector N jj) (laurentPower N n (-1))
end twist
section supp
variable {n : ℕ}
def SupportDegree {P : Type*} [Zero P] (d : ℕ) (K : Finset (Fin n) → P) : Prop := ∀ J, J.card ≠ d → K J = 0
def columnDegree (mu : Fin n → ℤ) (c : ℤ) : ℕ := if 1 ≤ c then colH mu c else n - colH mu c
end supp
section filt
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)
def ComponentsInFiltration (s : ℤ) (K : Finset (Fin n) → Q) : Prop := ∀ J, K J ∈ Fl.F s
end filt
section final
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))
abbrev laurentDegreeFiltration (N n : ℕ) (e : ℤ) : flt_Fil (TwistedRing N n) := laurentCoeffFiltration ℤ n (Fin N × Fin n) e
def columnBoundEntry (x c : ℤ) : ℤ := if 1 ≤ c then (if c ≤ x then 1 else 0) else (if ¬ c ≤ x then -1 else 0)
end final
end Formalism.MainNotions.LemmaBAlt


