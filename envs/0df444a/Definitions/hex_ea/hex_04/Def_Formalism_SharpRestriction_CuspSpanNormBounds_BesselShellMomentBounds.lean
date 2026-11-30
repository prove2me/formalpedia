-- Prove2me | Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:20.392058+00:00
-- url     : https://prove2.me/theorems/ea044636-d98a-4833-80bf-7e3973e5c844
-- title:
--   Bessel Shell Moment Bounds
-- statement:
--   Definitions and structural lemmas for Bessel Shell Moment Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
section PieceB2a
open Finset
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
section Pts
variable {K : Type} [Field K]
def pS (bs : List (K × ℕ)) (p : ℕ) : ℕ := ((bs.map Prod.snd).take p).sum
variable {d : ℕ}
def toComp (γ : Point K d) : Composition d where
  blocks := γ.1.map Prod.snd
  blocks_pos := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
    exact (γ.2.1 b hb).2
  blocks_sum := γ.2.2
theorem toComp_length (γ : Point K d) : (toComp γ).length = γ.1.length := by
  simp [toComp, Composition.length]
def toT (γ : Point K d) : Fin (toComp γ).length → K :=
  fun a => (γ.1[a.val]'(lt_of_lt_of_eq a.2 (toComp_length γ))).1
def toSig (γ : Point K d) : Σ c : Composition d, (Fin c.length → K) := ⟨toComp γ, toT γ⟩
def ofSig (x : Σ c : Composition d, (Fin c.length → K)) : List (K × ℕ) :=
  List.ofFn (fun a => (x.2 a, x.1.blocksFun a))
end Pts
end Formalism.MainNotions.BesselShellMomentBounds
end PieceB2a
section PieceB2b
open Finset NumberField
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
section Places
variable (D : D7)
instance instCM : NumberField.IsCMField D.host.E := D.host.isCMField_hostE
noncomputable def plOf (v : D.what₂.Tau) : InfinitePlace D.host.E := InfinitePlace.mk (plEmb D v)
end Places
end Formalism.MainNotions.BesselShellMomentBounds
end PieceB2b
section PieceB2c
open Finset NumberField
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
end Formalism.MainNotions.BesselShellMomentBounds
end PieceB2c
noncomputable section PieceB1
open MeasureTheory Matrix Finset
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
section ThmB
variable (D : D7)
def wLoc (v : D.what₂.Tau) (γ : Point D.host.E (D.R.rS + 1)) : ℝ :=
  ((blockEnds D 0 γ.1).map fun l =>
    if hl : l ≤ D.R.rS + 1 then (1 + absV D v (leadMinorK (ptMat γ) l hl) ^ 2) ^ 2 else 1).prod
def dLoc (v : D.what₂.Tau) (γ : Point D.host.E (D.R.rS + 1)) : ℝ :=
  absV D v (leadMinorK (ptMat γ) (D.R.rS + 1) le_rfl) ^ 2
def nLoc (T T' : ℕ) (v : D.what₂.Tau) (γ : Point D.host.E (D.R.rS + 1)) : ℝ :=
  ptWeight D.R.k D.R.rS (T : ℝ) (T' : ℝ) (ptLoc D v γ)
def WLoc (T T' : ℕ) (v : D.what₂.Tau) (γ : Point D.host.E (D.R.rS + 1)) : ℝ :=
  absV D v (Gglob D T T' γ) * ((blockEnds D 0 γ.1).map fun l =>
    if hl : l ≤ D.R.rS + 1 then absV D v (leadMinorK (ptMat γ) l hl) ^ 2 else 1).prod
def alf (i : ℕ) : ℝ := D.host.rdE ^ (-((D.R.rS : ℤ) - (i : ℤ)))
def OnePlace (Ch Cg dist : ℝ) (P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop) (A : ℕ) (CK : ℝ) (e : ℕ)
    (p : ℝ) : Prop :=
  ∀ (T T' : ℕ) (b : ℝ) (X : BData D Ch Cg T T' b dist), P T T' b X →
    ∀ γ : Point D.host.E (D.R.rS + 1), IsBPt D T T' γ → ∀ v,
    ENNReal.ofReal (wLoc D v γ ^ 2 * (1 + dLoc D v γ) ^ A * nLoc D T T' v γ * WLoc D T T' v γ ^ p) *
        orbSq (X.L v) (X.f v) (turnPt (ptLoc D v γ)) ≤
      ENNReal.ofReal (b ^ (CK * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e) *
          max 1 (1 / absV D v (Gglob D T T' γ)) ^ A) * jNorm2 (X.L v) (X.f v) (X.μsec v)
variable {D}
end ThmB
end Formalism.MainNotions.BesselShellMomentBounds
end PieceB1
section PieceA
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
def AdmOpen (D : D7) (Gm : GM) (CB Co Cd C0 CA Cg₁ Cg₂ c C₁ : ℝ) (Ks : ℕ) (E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq : ℝ) : Prop :=
  adm1 D CB ∧ adm2 D ∧ adm3a D ∧ RTTRelation D ∧ adm5 D ∧ adm6 D ∧ adm7 D CB Co Cd ∧ DualityForLists D ∧ adm9 D CB ∧ adm10 D C0 CA ∧
    adm11 D Cg₁ Cg₂ ∧ adm12 D CB ∧ adm13 D Gm Ks E₀ Eg E₁ E₂ ∧ adm15 D Gm Ks E₀ Eg E₁ E₂ ∧ adm17 D Gm Ks E₀ Eg E₁ E₂ E₃ ∧
    ShortGridGramBound D Gm CB Cs ∧ LiftGridGramBound D Gm CB Cs ∧ LargeBlockGridBound D Gm CB Cs C₃ ∧ UniformGridGramBound D Gm CB Cs C₃ ∧
    adm18 D ∧ DualTranslationPrinciple D ∧ adm19 D ∧ adm20 D ∧ adm21 D c C₁ ∧ adm22 D Ch Cg Cq ∧ CapelliEigenvalueAlt D
end Formalism.MainNotions.BesselShellMomentBounds
end PieceA
section PieceE92
open Finset
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.P Formalism.MainNotions.S.Pv.Frames
def wordOf {ι : Type} (ls : List ι) (α : ι → ℕ) : List ι := ls.flatMap fun l => List.replicate (α l) l
def mulOp {X W : Type} [AddCommGroup W] [Module ℂ W] (φ : X → ℂ) : Module.End ℂ (X → W) where
  toFun F := fun q => φ q • F q
  map_add' F G := by ext q; simp
  map_smul' c F := by
    funext q
    show φ q • (c • F q) = c • (φ q • F q)
    exact smul_comm _ _ _
def nat1 {n : ℕ} (ν : Fin n → ℤ) : ℕ := ∑ s, (ν s).natAbs
def FamilyDerivativeExpansion (D : D7) (Ch Cg Cq Cb : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b κ : ℝ) (p : ℕ)
    (Hν : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) → Type) [∀ ν, NormedAddCommGroup (Hν ν)]
    [∀ ν, InnerProductSpace ℂ (Hν ν)] [∀ ν, CompleteSpace (Hν ν)]
    (σν : ∀ ν, Mx D.R.k D.R.rS → (Hν ν →L[ℂ] Hν ν)) (fν : ∀ _ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
      Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)),
    (κ = 1 ∨ κ = ka) → LocOk0 D Ch Cg L L.lam ka b κ → Formalism.MainNotions.OnePlaceEstimates.GapAndSizeRange D Cg Cq L p →
    IsSection D.R.k D.R.rS L.z L.z' μsec →
    (∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ, ∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) →
      IsDSHpk D.R.k D.R.rS L.ε (L.lam + fun a => (ν a : ℝ)) (σν ν) ∧ IsKFinCoefH (σν ν) (fν ν) ∧
      (jNorm2 L (fν ν) μsec = 1 ∨
        ((∀ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q → L.J (fν ν) (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0) ∧
          ∀ f' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH (σν ν) f' →
            ∀ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q → L.J f' (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0))) →
    ∀ (μ : Fin (2 * D.R.rS + D.R.k + 1) → ℤ) (l : Fin (D.R.rS + 1)),
      ∑ s, |(μ s : ℝ)| + ((l : ℕ) + 1 : ℕ) ≤ ((D.R.rS + 1) * p : ℕ) →
      ∃ a : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) →₀ ℂ,
        (∀ ν ∈ a.support, ∑ s, |(ν s : ℝ)| ≤ ((l : ℕ) + 1 : ℕ)) ∧
        (a.sum fun _ c => ‖c‖) ≤ b ^ (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) ∧
        ∀ q : (Fin D.R.rS → ℂ) × ℂ, (∀ i, q.1 i ≠ 0) →
          Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z' < Complex.normSq q.2 →
          Dbig ((l : ℕ) + 1) q • L.J (fν μ) (bigCell D.R.k D.R.rS q.1 (μsec q.2)) =
            a.sum fun ν c => c • L.J (fν (μ + ν)) (bigCell D.R.k D.R.rS q.1 (μsec q.2))
end Formalism.MainNotions.BesselShellMomentBounds
end PieceE92
noncomputable section PieceN92
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.Frames
section HS
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end HS
section Loc
variable {k r : ℕ}
def dens (L : LocBessel k r) (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (p : (Fin r → ℂ) × ℂ) : ℝ :=
  bcWeight k r (Tz k r L.z) (Tz k r L.z') p * hsNormSq (L.J F (bigCell k r p.1 (μsec p.2)))
end Loc
def JMeas (D : D7) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mx D.R.k D.R.rS → (H →L[ℂ] H))
    (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)),
    IsSection D.R.k D.R.rS L.z L.z' μsec → IsDSHpk D.R.k D.R.rS L.ε lam' σ → IsKFinCoefH σ f →
    Measurable (dens L f μsec)
def ExFam (D : D7) (Ch Cg Cq : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b κ : ℝ) (p : ℕ)
    (f0 : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)),
    (κ = 1 ∨ κ = ka) → LocOk0 D Ch Cg L L.lam ka b κ → Formalism.MainNotions.OnePlaceEstimates.GapAndSizeRange D Cg Cq L p →
    IsSection D.R.k D.R.rS L.z L.z' μsec → IsKFinCoefH L.σ f0 → jNorm2 L f0 μsec = 1 →
    ∃ (Hν : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) → Type) (_ : ∀ ν, NormedAddCommGroup (Hν ν))
      (_ : ∀ ν, InnerProductSpace ℂ (Hν ν)) (_ : ∀ ν, CompleteSpace (Hν ν))
      (σν : ∀ ν, Mx D.R.k D.R.rS → (Hν ν →L[ℂ] Hν ν)) (fν : ∀ _ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
        Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)), fν 0 = f0 ∧
      ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ, ∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) →
        IsDSHpk D.R.k D.R.rS L.ε (L.lam + fun a => (ν a : ℝ)) (σν ν) ∧ IsKFinCoefH (σν ν) (fν ν) ∧
        (jNorm2 L (fν ν) μsec = 1 ∨
          ((∀ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q → L.J (fν ν) (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0) ∧
            ∀ f' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH (σν ν) f' →
              ∀ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q → L.J f' (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0))
end Formalism.MainNotions.BesselShellMomentBounds
end PieceN92
noncomputable section PieceM93
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
def CloudNodeShape (D : D7) (Ch Cg : ℝ) (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (ka b bv : ℝ) (Bf : L.Hs → L.Wp) (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) (w : L.Hs)
    (j : ℕ) : Prop :=
  LocOk0 D Ch Cg L lam0 ka b ka ∧
    Cg * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ bv ∧ ShapeS L.u lam0 bv ∧
    IsBesselMapSm L.z (psi D.R.k D.R.rS L.z L.c) L.σ L.π Bf ∧
    IsHaarOn (UH (Hpk D.R.k D.R.rS)) μG ∧ IsHaarOn (Sset D.R.k D.R.rS L.z) μS ∧ IsQuotMeas μG μS νq ∧
    (∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) L.σ, l2SG νq (fun g => Bf (L.σ g v)) = (‖v‖₊ : ENNReal) ^ 2) ∧
    IsCayleyU D.R.k D.R.rS L.ε P ∧ w ∈ shell L P j ∧ w ≠ 0
def H1 (D : D7) (C2 b ka : ℝ) : ℝ :=
  b ^ (C2 * ((2 * D.R.rS + 2 : ℕ) : ℝ)) * (1 + 1 / ka) ^ (2 * D.R.rS + 2)
def la (D : D7) (L : LocBessel D.R.k D.R.rS) (a : Fin (D.R.rS + 1)) (g : Mx D.R.k D.R.rS) : ℝ :=
  lA D.R.k D.R.rS L.z g a
def ShellMomentBound (D : D7) (Ch Cg Cq C1 C2 : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (Bf : L.Hs → L.Wp)
    (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) (w : L.Hs) (j : ℕ),
    CloudNodeShape D Ch Cg L lam0 ka b bv Bf μG μS νq P w j →
    ∀ q : ℕ, l1 L.lam lam0 + (q : ℝ) ≤ q0 Cq (2 * D.R.rS + 2) L.ε L.u lam0 →
      (j : ℝ) + 2 * q ≤ bv / (C1 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2) →
      Emom L Bf νq w (fun g => ENNReal.ofReal (la D L 0 g ^ (2 * q))) ≤ ENNReal.ofReal (H1 D C2 b ka ^ (2 * q))
def ShellEnergyBound (D : D7) (Ch Cg Cq C1 : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (Bf : L.Hs → L.Wp)
    (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) (w : L.Hs) (j : ℕ),
    CloudNodeShape D Ch Cg L lam0 ka b bv Bf μG μS νq P w j →
    l1 L.lam lam0 ≤ q0 Cq (2 * D.R.rS + 2) L.ε L.u lam0 →
    ∀ (q : ℕ) (a : ℕ) (ha : a < D.R.rS),
      Emom L Bf νq w (fun g => ENNReal.ofReal ((la D L ⟨a + 1, by omega⟩ g / la D L ⟨a, by omega⟩ g) ^ (2 * q))) ≤
        ENNReal.ofReal ((C1 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 * (b + j + q) / ka) ^ (2 * q))
def ShellLowestCoordinateBound (D : D7) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS), ∀ g ∈ UH (Hpk D.R.k D.R.rS),
    Tz D.R.k D.R.rS L.z ≤ la D L (Fin.last D.R.rS) g ^ 2
def ShellTailBound (D : D7) (Ch Cg Cq C1 C2 : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (Bf : L.Hs → L.Wp)
    (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) (w : L.Hs) (j : ℕ),
    CloudNodeShape D Ch Cg L lam0 ka b bv Bf μG μS νq P w j →
    ∀ q : ℕ, l1 L.lam lam0 + (((2 * D.R.rS + 2) * q : ℕ) : ℝ) ≤ q0 Cq (2 * D.R.rS + 2) L.ε L.u lam0 →
      (((2 * D.R.rS + 2) * q + j : ℕ) : ℝ) ≤ bv / (C1 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 4) →
      (∀ a : Fin (D.R.rS + 1),
        Emom L Bf νq w (fun g => ENNReal.ofReal (la D L a g ^ (2 * q))) ≤ ENNReal.ofReal (H1 D C2 b ka ^ (2 * q)) ∧
        Emom L Bf νq w (fun g => ENNReal.ofReal ((la D L a g)⁻¹ ^ (2 * q))) ≤
          ENNReal.ofReal (H1 D C2 b ka ^ (2 * q))) ∧
      ∀ lam' : ℝ, 0 < lam' →
        Emom L Bf νq w
            (Set.indicator {g | ∃ a : Fin (D.R.rS + 1), lam' * H1 D C2 b ka ≤ max (la D L a g) (la D L a g)⁻¹} 1) ≤
          ENNReal.ofReal (2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) * lam' ^ (-(2 * (q : ℝ))))
def ShellCommonHypotheses (D : D7) (Ch Cg : ℝ) (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (ka b bv : ℝ) (Bf : L.Hs → L.Wp) (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) : Prop :=
  LocOk0 D Ch Cg L lam0 ka b ka ∧
    Cg * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ bv ∧ ShapeS L.u lam0 bv ∧
    IsBesselMapSm L.z (psi D.R.k D.R.rS L.z L.c) L.σ L.π Bf ∧
    IsHaarOn (UH (Hpk D.R.k D.R.rS)) μG ∧ IsHaarOn (Sset D.R.k D.R.rS L.z) μS ∧ IsQuotMeas μG μS νq ∧
    (∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) L.σ, l2SG νq (fun g => Bf (L.σ g v)) = (‖v‖₊ : ENNReal) ^ 2) ∧
    IsCayleyU D.R.k D.R.rS L.ε P
def LowestKTypeRightInvariant (D : D7) (Ch Cg : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (Bf : L.Hs → L.Wp)
    (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) (w : L.Hs),
    ShellCommonHypotheses D Ch Cg L lam0 ka b bv Bf μG μS νq P →
    w ∈ lowKSub L.ε L.lam (fun g => L.σ (P⁻¹ * g * P)) → w ≠ 0 →
    ∃ w0 ∈ shell L P 0, w0 ≠ 0 ∧ ∀ Φ : (Fin (D.R.rS + 1) → ℝ) → ENNReal, Measurable Φ →
      Emom L Bf νq w (fun g => Φ (fun a => la D L a g)) = Emom L Bf νq w0 (fun g => Φ (fun a => la D L a g))
section Geometry
variable {k r : ℕ}
local notation "NN" => 2 * r + k + 1
def yv (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (a : Fin (r + 1)) : EuclideanSpace ℂ (Fin (2 * r + k + 1)) :=
  WithLp.toLp 2 (g⁻¹ *ᵥ fvec k r z a)
def thetaH (k r : ℕ) : EuclideanSpace ℂ (Fin (2 * r + k + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 * r + k + 1)) :=
  Matrix.toEuclideanLin (Hpk k r)
end Geometry
section Meas
variable {k r : ℕ}
end Meas
section Arith
end Arith
def ShellSmooth (D : D7) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (P : Mx D.R.k D.R.rS) (j : ℕ), IsCayleyU D.R.k D.R.rS L.ε P →
    ∀ w ∈ shell L P j, w ∈ smoothVecs (k := D.R.k) (r := D.R.rS) L.σ
def PhMeas (D : D7) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (Bf : L.Hs → L.Wp) (w : L.Hs),
    IsBesselMapSm L.z (psi D.R.k D.R.rS L.z L.c) L.σ L.π Bf → w ∈ smoothVecs (k := D.R.k) (r := D.R.rS) L.σ →
    Measurable (Set.indicator {x : Mt D.R.k D.R.rS | Matrix.of x ∈ UH (Hpk D.R.k D.R.rS)}
      (fun x => ‖Bf (L.σ (Matrix.of x) w)‖))
def muE {k r : ℕ} (L : LocBessel k r) (Bf : L.Hs → L.Wp) (νq : Measure (Mt k r)) (w : L.Hs) : Measure (Mt k r) :=
  νq.withDensity fun x => (ENNReal.ofReal (‖w‖ ^ 2))⁻¹ * (‖Bf (L.σ (Matrix.of x) w)‖₊ : ENNReal) ^ 2
def ShellEnergyOneStep (D : D7) (Ch Cg Cq Cs : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (Bf : L.Hs → L.Wp)
    (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS),
    ShellCommonHypotheses D Ch Cg L lam0 ka b bv Bf μG μS νq P →
    l1 L.lam lam0 ≤ q0 Cq (2 * D.R.rS + 2) L.ε L.u lam0 →
    ∃ (ι : Type) (_ : Fintype ι) (Eop : ι → L.Hs → L.Hs),
      (∀ i j w, w ∈ shell L P j → Eop i w ∈ shell L P (j + 2)) ∧
      (∀ (j : ℕ) w, w ∈ shell L P j →
        ∑ i, ‖Eop i w‖ ^ 2 ≤ (Cs * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 * (b + j)) ^ 2 * ‖w‖ ^ 2) ∧
      ∀ (a : ℕ) (ha : a < D.R.rS) (j : ℕ) w, w ∈ shell L P j → ∀ g ∈ UH (Hpk D.R.k D.R.rS),
        (ka * la D L ⟨a + 1, by omega⟩ g / la D L ⟨a, by omega⟩ g) ^ 2 * ‖Bf (L.σ g w)‖ ^ 2 ≤
          ∑ i, ‖Bf (L.σ g (Eop i w))‖ ^ 2
def shellMomentSupremum (D : D7) (Ch Cg : ℝ) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (u : Fin D.R.k → ℝ) (ka b bv : ℝ) (q : ℕ)
    (μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (j : ℕ) : ENNReal :=
  ⨆ (L : LocBessel D.R.k D.R.rS) (Bf : L.Hs → L.Wp) (μG : Measure (Mt D.R.k D.R.rS)) (μS : Measure (Mt D.R.k D.R.rS))
    (νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) (w : L.Hs)
    (_ : L.lam = μ ∧ L.u = u ∧ CloudNodeShape D Ch Cg L lam0 ka b bv Bf μG μS νq P w j),
    Emom L Bf νq w (fun g => ENNReal.ofReal (la D L 0 g ^ (2 * q)))
def ShellMomentOneStep (D : D7) (Ch Cg Cq C1 C2 : ℝ) : Prop :=
  ∀ (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (u : Fin D.R.k → ℝ) (ka b bv : ℝ) (q : ℕ)
    (μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (j : ℕ),
    l1 μ lam0 + 1 ≤ q0 Cq (2 * D.R.rS + 2) (epsSH D.R) u lam0 →
    (j : ℝ) + 2 ≤ bv / (C1 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2) →
    shellMomentSupremum D Ch Cg lam0 u ka b bv (q + 1) μ j ≤
      ENNReal.ofReal (H1 D C2 b ka ^ 2) * ⨆ s, shellMomentSupremum D Ch Cg lam0 u ka b bv q (μ - Pi.single s 1) (j + 2)
def parAfter {n : ℕ} (μ : Fin n → ℝ) : List (Fin n) → (Fin n → ℝ)
  | [] => μ
  | s :: l => parAfter μ l - Pi.single s 1
end Formalism.MainNotions.BesselShellMomentBounds
end PieceM93
section PieceZ
namespace Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
structure BesselShellOpenHypotheses (D : D7) (Ch Aw Cu Cg Cq Cg' C1 CardSubmodulesOfIndexLePow Cs Cb Cgf Cf : ℝ) (A : ℕ) : Prop where
  bp : TheoremBPrimePointwise D Ch Cg Cb
  ubp : UniformityTheoremBPrime D Ch Cu Cg Cg' Cb
  p90 : FormalDegreeRatioAlt D
  p90d : FormalDegreeRatioDual D
  p90P : PieriNormPairing D Ch Cg Cq
  p91 : BesselLeadingMinorBound D Ch Cg Cq Cb
  conjugateExpansionNearLambda : BesselConjugatesEveryCell D Ch Cg Cq Cb
  p92c : BesselIterationNearParameter D Ch Cg Cq Cb
  fr : FrameBesselBound D Cgf Cf
  one1 : OnePlace D Ch Cg 0 (fun _ _ _ _ => True) A (Cb - 6) 4 0
  one3 : OnePlace D Ch Cg 0 (fun _ _ _ X => ∀ v, AllGaps (X.L v).lam (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) A (Cb - 6) 5
    (Aw * ((D.R.rS : ℝ) + 1) ^ 2)
  oneUnitaryFirstPlace : OnePlace D Ch Cg (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)
    (fun _ _ _ X => (∀ v, RngU D Cu Cg' (X.L v).lam (lamSH D.R (D.hc v))) ∧
      ∀ v, jNorm2 (X.L v) (X.f v) (X.μsec v) ≠ 0) A (Cb - 6) 4 0
  oneUnitaryThirdPlace : OnePlace D Ch Cg (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)
    (fun _ _ _ X => ((∀ v, RngU D Cu Cg' (X.L v).lam (lamSH D.R (D.hc v))) ∧
      ∀ v, jNorm2 (X.L v) (X.f v) (X.μsec v) ≠ 0) ∧
      ∀ v, AllGaps (lamSH D.R (D.hc v)) (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) A (Cb - 6) 5
    (Aw * ((D.R.rS : ℝ) + 1) ^ 2)
  exFam : ExFam D Ch Cg Cq
  jMeas : JMeas D
  shell : ShellSmooth D
  phMeas : PhMeas D
  lowK : LowestKTypeRightInvariant D Ch Cg
  shellMomentStep : ShellMomentOneStep D Ch Cg Cq C1 CardSubmodulesOfIndexLePow
  shellEnergyOneStep : ShellEnergyOneStep D Ch Cg Cq Cs
end Formalism.MainNotions.BesselShellMomentBounds
end PieceZ


