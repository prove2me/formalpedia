-- Prove2me | Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- name    : Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:16:47.827597+00:00
-- url     : https://prove2.me/theorems/a8bac158-0b61-4ee2-802a-6a5908d97a28
-- title:
--   Prime Degree Variant
-- statement:
--   Definitions and structural lemmas for Prime Degree Variant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
namespace Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
def blkHom (R : Type) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →* Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R where
  toFun A := Matrix.fromBlocks A 0 0 1
  map_one' := Matrix.fromBlocks_one
  map_mul' A B := by simp [Matrix.fromBlocks_multiply]
def embGL (R : Type) [CommRing R] (n N : ℕ) (h : n + 1 = N) : GL (Fin n) R →* GL (Fin N) R :=
  Units.map (((Matrix.reindexAlgEquiv R R (finSumFinEquiv.trans (finCongr h))).toAlgHom.toRingHom.toMonoidHom).comp
    (blkHom R n))
def lastGL (R : Type) [CommRing R] (N : ℕ) (a : Rˣ) : GL (Fin N) R :=
  diagGL R N (fun i => if i.1 + 1 = N then a else 1)
def wsum {k : ℕ} (l : DomWeight k) : ℤ := ∑ i, l.w i
def Interlace {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) : Prop :=
  ∀ i : Fin n, sg.w i ≤ lam.w ⟨i.1, by omega⟩ ∧ lam.w ⟨i.1 + 1, by omega⟩ ≤ sg.w i
def aa {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) (i : Fin n) : ℤ :=
  sg.w i - lam.w ⟨i.1 + 1, by omega⟩
def bb {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) (i : Fin n) : ℤ :=
  lam.w ⟨i.1, by omega⟩ - sg.w i
def D0 {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) : ℤ :=
  ∑ i : Fin n, (sg.w i - lam.w ⟨i.1 + 1, by omega⟩)
def D1 {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) : ℤ :=
  ∑ i : Fin n, min (lam.w ⟨i.1, by omega⟩ - lam.w ⟨i.1 + 1, by omega⟩) (D0 h lam sg)
def degZ {n N : ℕ} (lam : DomWeight N) (sg : DomWeight n) : ℤ := wsum lam - wsum sg
def Rset {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) (i : Fin n) : Finset ℤ :=
  Finset.Icc (lam.w ⟨i.1 + 1, by omega⟩) (min (lam.w ⟨i.1, by omega⟩) (lam.w ⟨i.1 + 1, by omega⟩ + D0 h lam sg))
def cBr {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) : ℤ :=
  ∏ i : Fin n, ∏ v ∈ (Rset h lam sg i).erase (sg.w i), ∏ j : Fin n, ((v - (i.1 : ℤ)) - sg.w j + (j.1 : ℤ))
def rowsZ {n N : ℕ} (h : n + 1 = N) (i : Fin n) : Fin (i.1 + 1) → Fin N :=
  fun p => if p.1 = i.1 then ⟨N - 1, by omega⟩ else ⟨p.1, by omega⟩
def xi (R : Type) [CommRing R] {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) :
    MvPolynomial (Fin N × Fin N) R :=
  ∏ i : Fin n, (Formalism.GradedWeylDivisibility.lpMinor R (i.1 + 1) (by omega) (by omega)) ^ (aa h lam sg i).toNat *
    (Formalism.GradedWeylDivisibility.initMinor R (rowsZ h i) (by omega)) ^ (bb h lam sg i).toNat
def cBd {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) : ℝ :=
  (((2 * lam.spread : ℤ) : ℝ)) ^ ((((N : ℤ) * D1 h lam sg : ℤ) : ℝ))
def brBd {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) : ℝ :=
  cBd h lam sg * Real.sqrt (Module.finrank ℂ (delSq ℂ N lam))
def IsIota {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n)
    (io : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ s ∈ nablaSq ℤ n sg, ∃ f ∈ nablaSq ℤ N lam,
    io (MvPolynomial.map (Int.castRingHom ℂ) s) = MvPolynomial.map (Int.castRingHom ℂ) f) ∧
  (∀ s ∈ nablaSq ℂ n sg, io s ∈ nablaSq ℂ N lam) ∧
  (∀ (g : GL (Fin n) ℂ), ∀ s ∈ nablaSq ℂ n sg,
    io (sqAct ℂ n sg g s) = sqAct ℂ N lam (embGL ℂ n N h g) (io s)) ∧
  io (extremal ℂ n sg) = ((cBr h lam sg : ℤ) : ℂ) • xi ℂ h lam sg ∧
  (∀ (a : ℂˣ), ∀ s ∈ nablaSq ℂ n sg,
    sqAct ℂ N lam (lastGL ℂ N a) (io s) = ((a ^ degZ lam sg : ℂˣ) : ℂ) • io s) ∧
  (∀ s ∈ nablaSq ℂ n sg,
    (normFock lam (io s) (io s)).re ≤ brBd h lam sg ^ 2 * (normFock sg s s).re)
def IsBr {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n)
    (br : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ) : Prop :=
  (∀ f ∈ delSq ℤ N lam, ∃ g ∈ delSq ℤ n sg,
    br (MvPolynomial.map (Int.castRingHom ℂ) f) = MvPolynomial.map (Int.castRingHom ℂ) g) ∧
  (∀ f ∈ delSq ℂ N lam, br f ∈ delSq ℂ n sg) ∧
  (∃ f ∈ delSq ℂ N lam, br f ≠ 0) ∧
  (∀ (g : GL (Fin n) ℂ), ∀ f ∈ delSq ℂ N lam,
    br (sqAct ℂ N lam (embGL ℂ n N h g) f) = sqAct ℂ n sg g (br f)) ∧
  (∀ (a : ℂˣ), ∀ f ∈ delSq ℂ N lam,
    br (sqAct ℂ N lam (lastGL ℂ N a) f) = ((a ^ degZ lam sg : ℂˣ) : ℂ) • br f) ∧
  (∀ f ∈ delSq ℂ N lam,
    (normFock sg (br f) (br f)).re ≤ brBd h lam sg ^ 2 * (normFock lam f f).re)
def IsTranspose {n N : ℕ} (lam : DomWeight N) (sg : DomWeight n)
    (io : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ)
    (br : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ) : Prop :=
  ∀ s ∈ nablaSq ℂ n sg, ∀ f ∈ delSq ℂ N lam, normFock lam (io s) f = normFock sg s (br f)
def Branch {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) : Prop :=
  cBr h lam sg ≠ 0 ∧ |((cBr h lam sg : ℤ) : ℝ)| ≤ cBd h lam sg ∧ xi ℂ h lam sg ≠ 0 ∧
  degZ lam sg = lam.w ⟨0, by omega⟩ - D0 h lam sg ∧
  ∃ (io : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ)
    (br : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ),
    IsIota h lam sg io ∧ IsBr h lam sg br ∧ IsTranspose lam sg io br
def Conclusion6 : Prop :=
  ∀ (n N : ℕ) (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n), Interlace h lam sg → Branch h lam sg
def BranchingTransposeMap : Prop :=
  ∀ (n N : ℕ) (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n), Interlace h lam sg →
    ∃ br : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ, IsBr h lam sg br
def StandardMonomialSpanAlt : Prop := Formalism.GradedWeylDivisibility.StandardMonomialSpan
def WeylDualLattice : Prop := Formalism.BasicNotions.FactDelDualNabla
def WeylModuleIrreducible : Prop :=
  ∀ (N : ℕ) (lam : DomWeight N), nablaSq ℂ N lam = delSq ℂ N lam ∧
    (∀ U : Submodule ℂ (MvPolynomial (Fin N × Fin N) ℂ), U ≤ nablaSq ℂ N lam →
      (∀ (g : GL (Fin N) ℂ), ∀ f ∈ U, sqAct ℂ N lam g f ∈ U) → U = ⊥ ∨ U = nablaSq ℂ N lam) ∧
    ∀ f ∈ nablaSq ℂ N lam,
      (∀ g : GL (Fin N) ℂ, (∀ i j, j < i → g i j = 0) → (∀ i, g i i = 1) → sqAct ℂ N lam g f = f) →
      ∃ c : ℂ, f = c • extremal ℂ N lam
def BranchingLawGL : Prop :=
  ∀ (n N : ℕ) (h : n + 1 = N) (lam : DomWeight N),
    (∀ (mu : DomWeight n) (φ φ' : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ),
      (∀ ψ ∈ ({φ, φ'} : Set _), (∀ s ∈ nablaSq ℂ n mu, ψ s ∈ nablaSq ℂ N lam) ∧
        ∀ (g : GL (Fin n) ℂ), ∀ s ∈ nablaSq ℂ n mu,
          ψ (sqAct ℂ n mu g s) = sqAct ℂ N lam (embGL ℂ n N h g) (ψ s)) →
      (∃ s ∈ nablaSq ℂ n mu, φ' s ≠ 0) →
      Interlace h lam mu ∧ ∃ c : ℂ, ∀ s ∈ nablaSq ℂ n mu, φ s = c • φ' s) ∧
    nablaSq ℂ N lam = ⨆ (mu : DomWeight n) (_ : Interlace h lam mu)
      (φ : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ)
      (_ : (∀ s ∈ nablaSq ℂ n mu, φ s ∈ nablaSq ℂ N lam) ∧
        ∀ (g : GL (Fin n) ℂ), ∀ s ∈ nablaSq ℂ n mu,
          φ (sqAct ℂ n mu g s) = sqAct ℂ N lam (embGL ℂ n N h g) (φ s)), (nablaSq ℂ n mu).map φ
def SchurOrthogonalityUnitary : Prop :=
  ∀ (N : ℕ) (lam : DomWeight N), ∀ s ∈ nablaSq ℂ N lam,
    (∀ x ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖MvPolynomial.eval (fun v : Fin N × Fin N => x v.1 v.2) s‖ ≤ 1) →
    (normFock lam s s).re ≤ (Module.finrank ℂ (delSq ℂ N lam) : ℝ)
def Adm6 : Prop := StandardMonomialSpanAlt ∧ WeylDualLattice ∧ WeylModuleIrreducible ∧ BranchingLawGL ∧ SchurOrthogonalityUnitary
def ShareFromInputs : Prop := Adm6 → Conclusion6
def BranchingScaling : Prop :=
  ∀ (n N : ℕ) (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n)
    (io : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ)
    (br : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ),
    IsIota h lam sg io → IsBr h lam sg br → ∀ a : ℂˣ,
    (∀ s ∈ nablaSq ℂ n sg,
      (normFock lam (sqAct ℂ N lam (lastGL ℂ N a⁻¹) (io s)) (sqAct ℂ N lam (lastGL ℂ N a⁻¹) (io s))).re ≤
        ‖(a : ℂ)‖ ^ (-(2 * degZ lam sg)) * brBd h lam sg ^ 2 * (normFock sg s s).re) ∧
    (∀ f ∈ delSq ℂ N lam,
      (normFock sg (br f) (br f)).re ≤ ‖(a : ℂ)‖ ^ (-(2 * degZ lam sg)) * brBd h lam sg ^ 2 *
        (normFock lam (sqAct ℂ N lam (lastGL ℂ N a) f) (sqAct ℂ N lam (lastGL ℂ N a) f)).re)
def PairwiseIndependentOrbitPoints : Prop :=
  ∀ (n N : ℕ) (h : n + 1 = N) (hn : 0 < n) (lam : DomWeight N) (sg : DomWeight n), Interlace h lam sg →
    lam.w ⟨1, by omega⟩ + D0 h lam sg ≤ lam.w ⟨0, by omega⟩ →
    |((cBr h lam sg : ℤ) : ℝ)| ≤
      (((2 * (sg.w ⟨0, hn⟩ - lam.w ⟨N - 1, by omega⟩) + (N : ℤ) : ℤ) : ℝ)) ^ ((((n : ℤ) * D1 h lam sg : ℤ) : ℝ)) ∧
    ∀ lam' : DomWeight N, (∀ i : Fin N, i.1 ≠ 0 → lam'.w i = lam.w i) →
      lam'.w ⟨1, by omega⟩ + D0 h lam' sg ≤ lam'.w ⟨0, by omega⟩ →
      cBr h lam' sg = cBr h lam sg ∧ D1 h lam' sg = D1 h lam sg
section Abstract
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
def laG (G : Type) [Fintype G] : ℝ := Real.log (Fintype.card G : ℝ)
def IsGLat (A : HLat K) (ρ : Representation K G A.V) : Prop :=
  A.Good ∧ (∀ g, ∀ x ∈ A.L, ρ g x ∈ A.L) ∧
  ∀ g v x, Formalism.HermitianLatticesTheory.normAt A.b A.X v (ρ g x) = Formalism.HermitianLatticesTheory.normAt A.b A.X v x
structure GoodSet (K : Type) [Field K] (G : Type) [Group G] where
  S : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  W : S → Type
  [acgW : ∀ s, AddCommGroup (W s)]
  [modW : ∀ s, Module K (W s)]
  [fdW : ∀ s, FiniteDimensional K (W s)]
  [ntW : ∀ s, Nontrivial (W s)]
  tau : ∀ s, Representation K G (W s)

  irr : ∀ s, Function.Surjective (tau s).asAlgebraHom

  inj : Function.Injective fun s g => LinearMap.trace K (W s) (tau s g)
attribute [instance] GoodSet.finS GoodSet.decS GoodSet.acgW GoodSet.modW GoodSet.fdW GoodSet.ntW
structure Pair (K : Type) [Field K] (G : Type) [Group G] where
  H : Subgroup G
  chi : H →* Kˣ
def eS (T : GoodSet K G) (s : T.S) : MonoidAlgebra K G :=
  ∑ x : G, (((Module.finrank K (T.W s) : ℕ) : K) / ((Fintype.card G : ℕ) : K) *
    LinearMap.trace K (T.W s) (T.tau s x⁻¹)) • MonoidAlgebra.of K G x
def eG (T : GoodSet K G) : MonoidAlgebra K G := ∑ s, eS T s
open Classical in

def eps (P : Pair K G) : MonoidAlgebra K G :=
  ((Nat.card P.H : ℕ) : K)⁻¹ • ∑ x : G, if h : x ∈ P.H then
    (((P.chi ⟨x, h⟩)⁻¹ : Kˣ) : K) • MonoidAlgebra.of K G x else 0
def nS (T : GoodSet K G) (P : Pair K G) (s : T.S) : ℕ :=
  Module.finrank K (LinearMap.range ((T.tau s).asAlgebraHom (eps P)))
def M1 (T : GoodSet K G) (P0 : Pair K G) : Prop := ∀ s, nS T P0 s = 1
variable (A : HLat K) (ρ : Representation K G A.V)
def cutE (e : Module.End K A.V) (M : Submodule (𝓞 K) A.V) : Submodule (𝓞 K) A.V :=
  M ⊓ (LinearMap.range e).restrictScalars (𝓞 K)
def imgE (e : Module.End K A.V) (M : Submodule (𝓞 K) A.V) : Submodule (𝓞 K) A.V :=
  M.map (LinearMap.restrictScalars (𝓞 K) e)
def dimE (e : Module.End K A.V) : ℕ := Module.finrank K (LinearMap.range e)
def cut (a : MonoidAlgebra K G) (M : Submodule (𝓞 K) A.V) : Submodule (𝓞 K) A.V :=
  cutE A (ρ.asAlgebraHom a) M
def img (a : MonoidAlgebra K G) (M : Submodule (𝓞 K) A.V) : Submodule (𝓞 K) A.V :=
  imgE A (ρ.asAlgebraHom a) M
def dimOf (a : MonoidAlgebra K G) : ℕ := dimE A (ρ.asAlgebraHom a)
def rkL (M : Submodule (𝓞 K) A.V) : ℕ := Formalism.HN.rkK M
def degL (M : Submodule (𝓞 K) A.V) : ℝ := (Formalism.HN.rkK M : ℝ) * Formalism.HN.muDef A.b A.X M
def muMaxL (M : Submodule (𝓞 K) A.V) : ℝ := Formalism.HN.muMaxDef A.b A.X M
def lenAt {V : Type} [AddCommGroup V] [Module (𝓞 K) V] (w : HeightOneSpectrum (𝓞 K))
    (M N : Submodule (𝓞 K) V) : ℕ∞ :=
  letI : w.asIdeal.IsPrime := w.isPrime
  Module.length (Localization.AtPrime w.asIdeal)
    (LocalizedModule w.asIdeal.primeCompl (↥M ⧸ N.comap M.subtype))
def idxAt {V : Type} [AddCommGroup V] [Module (𝓞 K) V] (w : HeightOneSpectrum (𝓞 K))
    (M N : Submodule (𝓞 K) V) : ℤ :=
  ((lenAt w M N).toNat : ℤ) - ((lenAt w N M).toNat : ℤ)
def LocLe {V : Type} [AddCommGroup V] [Module (𝓞 K) V] (w : HeightOneSpectrum (𝓞 K)) (F : ℕ)
    (M N : Submodule (𝓞 K) V) : Prop :=
  ∀ x ∈ M, ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ (w.asIdeal ^ F) • N
def vCard (G : Type) [Fintype G] (w : HeightOneSpectrum (𝓞 K)) : ℤ := vAdd w ((Fintype.card G : ℕ) : K)
def IsFull (M : Submodule (𝓞 K) A.V) : Prop := M.FG ∧ Submodule.span K (M : Set A.V) = ⊤
def IsProj (e : Module.End K A.V) (n : ℕ) : Prop :=
  A.Good ∧ 0 < n ∧ e * e = e ∧ (∀ x ∈ A.L, ((n : ℕ) : 𝓞 K) • e x ∈ A.L) ∧
  ∀ v x y, Formalism.HermitianLatticesTheory.majAt A.b A.X v (e x) y = Formalism.HermitianLatticesTheory.majAt A.b A.X v x (e y)
end Abstract
section Lemma2
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def ProjectionSandwichLength (A : HLat K) (e : Module.End K A.V) (n : ℕ) : Prop :=
  (∀ x ∈ imgE A e A.L, ((n : ℕ) : 𝓞 K) • x ∈ cutE A e A.L) ∧
  cutE A e A.L ≤ imgE A e A.L ∧
  Nonempty ((↥(imgE A e A.L) ⧸ (cutE A e A.L).comap (imgE A e A.L).subtype) ≃ₗ[𝓞 K]
    (↥(imgE A (1 - e) A.L) ⧸ (cutE A (1 - e) A.L).comap (imgE A (1 - e) A.L).subtype)) ∧
  (∀ w : HeightOneSpectrum (𝓞 K),
    idxAt w (imgE A e A.L) (cutE A e A.L) = idxAt w (imgE A (1 - e) A.L) (cutE A (1 - e) A.L) ∧
    0 ≤ idxAt w (imgE A e A.L) (cutE A e A.L) ∧
    idxAt w (imgE A e A.L) (cutE A e A.L) ≤
      (min (dimE A e) (dimE A (1 - e)) : ℕ) * vAdd w ((n : ℕ) : K)) ∧
  (∀ ψ : Module.Dual K A.V, ψ ∘ₗ e = ψ →
    (ψ ∈ Formalism.HN.dualLat (cutE A e A.L) ↔ ∃ φ ∈ A.dualL, ψ = φ ∘ₗ e))
def DegreeKernelLowerBound (A : HLat K) (e : Module.End K A.V) (n : ℕ) : Prop :=
  degL A A.L - (dimE A (1 - e) : ℝ) * (muMaxL A A.L + 2 * Real.log (n : ℝ)) ≤ degL A (cutE A e A.L)
def KernelIndexFullLattice (A : HLat K) (e : Module.End K A.V) : Prop :=
  ∀ Th : Submodule (𝓞 K) A.V, IsFull A Th →
    (∀ (w : HeightOneSpectrum (𝓞 K)) (F : ℕ), LocLe w F Th A.L →
      idxAt w (cutE A e A.L) (cutE A e Th) ≤ idxAt w A.L Th - (F : ℤ) * (dimE A (1 - e) : ℤ)) ∧
    (∀ (w : HeightOneSpectrum (𝓞 K)) (F : ℕ), LocLe w 0 ((w.asIdeal ^ F) • Th) A.L →
      idxAt w (cutE A e A.L) (cutE A e Th) ≤ idxAt w A.L Th + (F : ℤ) * (dimE A (1 - e) : ℤ)) ∧
    cutE A e Th ≤ imgE A e Th
def projection_sandwich_lattice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (A : HLat K) (ρ : Representation K G A.V),
    IsGLat A ρ → ProjectionSandwichLength A (ρ.asAlgebraHom (eG T)) (Fintype.card G)
def MassRatio₂ : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (A : HLat K) (ρ : Representation K G A.V),
    IsGLat A ρ → DegreeKernelLowerBound A (ρ.asAlgebraHom (eG T)) (Fintype.card G)
def kernel_index_full_lattice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (A : HLat K) (ρ : Representation K G A.V),
    IsGLat A ρ → KernelIndexFullLattice A (ρ.asAlgebraHom (eG T))
def projection_lemma_base_level : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (A : HLat K) (e : Module.End K A.V) (n : ℕ), IsProj A e n → ProjectionSandwichLength A e n ∧ DegreeKernelLowerBound A e n ∧ KernelIndexFullLattice A e
end Lemma2
section Lemma4
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
def rS (T : GoodSet K G) (P0 : Pair K G) (A : HLat K) (ρ : Representation K G A.V) (s : T.S) : ℕ :=
  rkL A (cut A ρ (eps P0 * eS T s) A.L)
def rkT (T : GoodSet K G) (P0 P : Pair K G) (A : HLat K) (ρ : Representation K G A.V) : ℕ :=
  ∑ s, nS T P s * rS T P0 A ρ s
def delRk (T : GoodSet K G) (P0 P : Pair K G) (A : HLat K) (ρ : Representation K G A.V)
    (Gam : ∀ s : T.S, Matrix (Fin (nS T P s)) (Fin (nS T P s)) (𝓞 K)) (w : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ s, ((nS T P s * rS T P0 A ρ s : ℕ) : ℝ) *
    ((vAdd w (algebraMap (𝓞 K) K (Gam s).det) : ℝ) / (nS T P s : ℝ) + (vCard (K := K) G w : ℝ))
def Conclusion4a : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (P0 P : Pair K G), M1 T P0 →
    ∀ (A : HLat K) (ρ : Representation K G A.V), IsGLat A ρ →
      rkL A (cut A ρ (eps P * eG T) A.L) = rkT T P0 P A ρ ∧
      |degL A (cut A ρ (eps P * eG T) A.L) -
          ∑ s, (nS T P s : ℝ) * degL A (cut A ρ (eps P0 * eS T s) A.L)| ≤
        10 * laG G * (rkT T P0 P A ρ : ℝ) ∧
      (0 < rkT T P0 P A ρ →
        muMaxL A (cut A ρ (eps P * eG T) A.L) ≤ muMaxL A (cut A ρ (eps P0 * eG T) A.L) + 10 * laG G)
def Conclusion4b (C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (P0 P : Pair K G), M1 T P0 →
    ∃ Gam : ∀ s : T.S, Matrix (Fin (nS T P s)) (Fin (nS T P s)) (𝓞 K), (∀ s, (Gam s).det ≠ 0) ∧
      ∀ (A : HLat K) (ρ : Representation K G A.V) (B : Submodule (𝓞 K) A.V),
        IsGLat A ρ → IsGLat (K := K) (G := G) { A with L := B } ρ →
        (∀ w, 0 ≤ delRk T P0 P A ρ Gam w ∧
          |(idxAt w (cut A ρ (eps P * eG T) A.L) (cut A ρ (eps P * eG T) B) : ℝ) -
            ∑ s, (nS T P s : ℝ) *
              (idxAt w (cut A ρ (eps P0 * eS T s) A.L) (cut A ρ (eps P0 * eS T s) B) : ℝ)| ≤
            C * delRk T P0 P A ρ Gam w) ∧
        ∑ᶠ w, lw K w * delRk T P0 P A ρ Gam w ≤ 8 * laG G * (rkT T P0 P A ρ : ℝ)
def Conclusion4 (C : ℝ) : Prop := Conclusion4a ∧ Conclusion4b C
end Lemma4
section Lemma8
def eigP {K : Type} [Field K] (σ : K →+* ℂ) {G : Type} [Group G] (P : Pair K G)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Submodule ℂ V :=
  ⨅ h : P.H, LinearMap.ker (ρ (h : G) - (σ ((P.chi h : Kˣ) : K)) • LinearMap.id)
structure GMap (K : Type) [Field K] (σ : K →+* ℂ) (G : Type) [Group G] [Fintype G] (T : GoodSet K G)
    (EE : Type) [AddCommGroup EE] [Module ℂ EE] (ρE : Representation ℂ G EE) where
  VK : Type
  [acgK : AddCommGroup VK]
  [modK : Module K VK]
  [fdK : FiniteDimensional K VK]
  rhoK : Representation K G VK
  V : Type
  [acgV : AddCommGroup V]
  [modV : Module ℂ V]
  rho : Representation ℂ G V

  j : VK →ₛₗ[σ] V
  j_indep : ∀ (n : ℕ) (b : Fin n → VK), LinearIndependent K b → LinearIndependent ℂ (fun i => j (b i))
  j_span : Submodule.span ℂ (Set.range j) = ⊤
  j_eq : ∀ g x, j (rhoK g x) = rho g (j x)

  good : rhoK.asAlgebraHom (eG T) = 1
  io : V →ₗ[ℂ] EE
  io_eq : ∀ g x, io (rho g x) = ρE g (io x)
attribute [instance] GMap.acgK GMap.modK GMap.fdK GMap.acgV GMap.modV
namespace GMap
variable {K : Type} [Field K] {σ : K →+* ℂ} {G : Type} [Group G] [Fintype G] {T : GoodSet K G}
  {EE : Type} [AddCommGroup EE] [Module ℂ EE] {ρE : Representation ℂ G EE} (M : GMap K σ G T EE ρE)
def IsRat (U : Submodule ℂ M.V) : Prop := Submodule.span ℂ (M.j '' {x | M.j x ∈ U}) = U
def form (a : MonoidAlgebra K G) : Set EE := Set.range fun x : M.VK => M.io (M.j (M.rhoK.asAlgebraHom a x))
end GMap
def Conclusion8 : Prop :=
  ∀ (K : Type) [Field K] (σ : K →+* ℂ) (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (P0 : Pair K G),
    M1 T P0 → ∀ (EE : Type) [AddCommGroup EE] [Module ℂ EE] (ρE : Representation ℂ G EE)
      (M : GMap K σ G T EE ρE),
      M.IsRat (LinearMap.ker M.io ⊓ eigP σ P0 M.rho) →
      M.IsRat (LinearMap.ker M.io) ∧
      M.form 1 = (AddSubgroup.closure {z | ∃ g, ∃ y ∈ M.form (eps P0), z = ρE g y} : Set EE)
def SameFormAllLevels : Prop :=
  ∀ (K : Type) [Field K] (σ : K →+* ℂ) (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (P0 : Pair K G),
    M1 T P0 → ∀ (EE : Type) [AddCommGroup EE] [Module ℂ EE] (ρE : Representation ℂ G EE)
      (M M' : GMap K σ G T EE ρE), M.form (eps P0) = M'.form (eps P0) →
      M.form 1 = M'.form 1 ∧ ∀ P : Pair K G, M.form (eps P) = M'.form (eps P)
end Lemma8
namespace Ten
section Tensor
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
def tens (a : ∀ i, MonoidAlgebra ℂ (G i)) : MonoidAlgebra ℂ (∀ i, G i) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => ∏ i, (a i).coeff (g i))
variable [DecidableEq ι]
def plc (i : ι) (a : MonoidAlgebra ℂ (G i)) : MonoidAlgebra ℂ (∀ i, G i) :=
  tens (Function.update (fun _ => 1) i a)
variable {P : ι → Type} [∀ i, Fintype (P i)]
open Classical in

def eGood (E : ∀ i, P i → MonoidAlgebra ℂ (G i)) (good : (∀ i, P i) → Prop) :
    MonoidAlgebra ℂ (∀ i, G i) :=
  ∑ p : ∀ i, P i, if good p then tens (fun i => E i (p i)) else 0
end Tensor
end Ten
section Record
open NumberField IsDedekindDomain
@[instance_reducible] def finiteLevelGroupFintype (D : D7) : Fintype (G0g D.nd) := by
  haveI : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  haveI : Finite (G0g D.nd) := inferInstance
  exact Fintype.ofFinite _
attribute [local instance] finiteLevelGroupFintype
structure GSp (D : D7) where
  V : Type
  [nacg : NormedAddCommGroup V]
  [ips : InnerProductSpace ℂ V]
  [fd : FiniteDimensional ℂ V]
  lat : Rows.OLat D.what₂.O (D.what₂.embLL.comp D.what₂.OtoLL) V
  act : Representation ℂ (G0g D.nd) V
attribute [instance] GSp.nacg GSp.ips GSp.fd
def GSp.IsGMod {D : D7} (S : GSp D) : Prop :=
  (∀ g x, ‖S.act g x‖ = ‖x‖) ∧ ∀ g, ∀ x ∈ S.lat.carrier, S.act g x ∈ S.lat.carrier
structure Prov (D : D7) (X : BaseLevelRowSide D) where

  T : GoodSet D.what₂.LL (G0g D.nd)

  T_e : ∀ g, (eG T).coeff g = ((D.nexp.eLL0 g : ↥D.LL0) : D.what₂.LL)

  psi0 : D.nexp.U →* (D.what₂.LL)ˣ

  Ps : Pair D.what₂.LL (G0g D.nd)

  EEK : Type
  [nacgEE : NormedAddCommGroup EEK]
  [ipsEE : InnerProductSpace ℂ EEK]
  [fdEE : FiniteDimensional ℂ EEK]

  sK : RowSide D EEK

  actEE : Representation ℂ (G0g D.nd) EEK

  actAmb : ∀ μ, Representation ℂ (G0g D.nd) (sK.Amb μ)

  cen_tie : ∀ μ z, sK.cen μ z = (actAmb μ).asAlgebraHom (z : MonoidAlgebra ℂ (G0g D.nd))

  MtK : D.what₂.Tup → ℕ → GSp D

  MjK : ℕ → GSp D

  thK : ∀ μ j, (MtK μ j).V →ₗ[ℂ] (MjK j).V

  rho : Representation D.what₂.LL (G0g D.nd) sK.RR.V

  j0 : X.principalHermitianLattice.V →ₗ[D.what₂.LL] sK.RR.V

  js : D.div.RR.V →ₗ[D.what₂.LL] sK.RR.V
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
def Prov.RK (Y : Prov D X) : HLat D.what₂.LL := Y.sK.RR
def Prov.P0 (Y : Prov D X) : Pair D.what₂.LL (G0g D.nd) := ⟨D.nexp.U, Y.psi0⟩
def Conclusion0 (D : D7) : Prop :=
  ∀ Y : ℝ, (∀ i, (D.host.g i : ℝ) ≤ 2 * Y) → lam0 D ≤ 2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * Real.log (2 * Y)
def Conclusion1 (Y : Prov D X) : Prop :=
  (∀ g x, ‖Y.actEE g x‖ = ‖x‖) ∧
  (∀ μ, (∀ g x, ‖Y.actAmb μ g x‖ = ‖x‖) ∧
    ∀ g, ∀ x ∈ (Y.sK.Mtilde μ).carrier, Y.actAmb μ g x ∈ (Y.sK.Mtilde μ).carrier) ∧
  (∀ μ, ∀ j ∈ Finset.Icc 1 D.R.m, (Y.MtK μ j).IsGMod) ∧
  (∀ j ∈ Finset.Icc 1 D.R.m, (Y.MjK j).IsGMod) ∧
  (∀ μ g x, Y.sK.iota μ (Y.actAmb μ g x) = Y.actEE g (Y.sK.iota μ x)) ∧
  (∀ μ g x, Y.sK.thetaUp μ (Y.actEE g x) = Y.actAmb μ g (Y.sK.thetaUp μ x)) ∧
  (∀ μ, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ g x,
    Y.thK μ j ((Y.MtK μ j).act g x) = (Y.MjK j).act g (Y.thK μ j x)) ∧
  (∀ μ, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ g x,
    LinearMap.adjoint (Y.thK μ j) ((Y.MjK j).act g x) = (Y.MtK μ j).act g (LinearMap.adjoint (Y.thK μ j) x))
def ExponentBlockSplitting (Y : Prov D X) : Prop := Y.actEE.asAlgebraHom D.ntypes.e0 = 1
def ErrorFirstTermSize (D : D7) : Prop :=
  (∀ μ j, 1 ≤ j → j ≤ D.R.m →
    ∀ (σ' : D.ntypes.Par) (k : Fin 2) (v : D.nd.PlG k) (f : Polynomial (ZMod (D.host.g k))),
    ∀ F ∈ D.ntypes.MtPar μ j σ',
      D.ntypes.onMt μ j (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F ≠ 0 → f = D.ntypes.labPar k σ' v) ∧
  (∀ μ (σ' : D.ntypes.Par) (k : Fin 2) (v : D.nd.PlG k) (f : Polynomial (ZMod (D.host.g k))),
    ∀ F ∈ D.ntypes.AmbPar μ σ',
      D.ntypes.onAmb μ (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F ≠ 0 →
        f = Formalism.MainNotions.ArithmeticCylinders.dualLab D k (D.ntypes.labPar k σ' v))
def SerSupp (D : D7) {V : Type} [AddCommGroup V] [Module ℂ V]
    (on : MonoidAlgebra ℂ (G0g D.nd) → Module.End ℂ V) (par : D.ntypes.Par → Submodule ℂ V)
    (lab : D.ntypes.Par → ∀ k : Fin 2, D.nd.PlG k → Polynomial (ZMod (D.host.g k))) (d : ℕ) : Prop :=
  ∃ (Pi : Type) (sp : Pi → Submodule ℂ V)
    (sup : Pi → ∀ k : Fin 2, D.nd.PlG k → Polynomial (ZMod (D.host.g k)))
    (blk : ∀ k : Fin 2, D.nd.PlG k → Polynomial (ZMod (D.host.g k))),
    (∀ k v, (blk k v).Monic ∧ (blk k v).natDegree = d) ∧
    (∀ σ', par σ' ≤ ⨆ P ∈ {P | ∀ k v, sup P k v = lab σ' k v * blk k v}, sp P) ∧
    ∀ P k v (f : Polynomial (ZMod (D.host.g k))),
      (∃ F ∈ sp P, on (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F ≠ 0) → sup P k v = f * blk k v
def SecondSentenceInputs (D : D7) : Prop :=
  (∀ μ j, 1 ≤ j → j ≤ D.R.m →
    SerSupp D (D.ntypes.onMt μ j) (D.ntypes.MtPar μ j) (fun σ' k v => D.ntypes.labPar k σ' v) D.R.t) ∧
  ∀ μ, SerSupp D (D.ntypes.onAmb μ) (D.ntypes.AmbPar μ)
    (fun σ' k v => Formalism.MainNotions.ArithmeticCylinders.dualLab D k (D.ntypes.labPar k σ' v)) (D.R.m * D.R.t)
def ThetaUpInV0Side {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (S : RowSide D EE) : Prop := ∀ μ, LinearMap.range (S.thetaUp μ) ≤ S.V0 μ
def ThetaUpInV0 (D : D7) : Prop := ∀ μ, LinearMap.range (D.what₂.thetaUp μ) ≤ D.what₂.V0 μ
def ThetaUpInV0Small (X : BaseLevelRowSide D) : Prop := ThetaUpInV0Side X.s
def IdempotentCentral (D : D7) : Prop := D.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))
def IsometricActionCond (Y : Prov D X) : Prop :=
  (∀ g x, ‖Y.actEE g x‖ = ‖x‖) ∧
  (∀ μ, (∀ g x, ‖Y.actAmb μ g x‖ = ‖x‖) ∧
    ∀ g, ∀ x ∈ (Y.sK.Mtilde μ).carrier, Y.actAmb μ g x ∈ (Y.sK.Mtilde μ).carrier) ∧
  (∀ μ, ∀ j ∈ Finset.Icc 1 D.R.m, (Y.MtK μ j).IsGMod) ∧
  (∀ j ∈ Finset.Icc 1 D.R.m, (Y.MjK j).IsGMod)
def MultiplicityEquivariance (Y : Prov D X) : Prop :=
  ∃ act : ∀ μ j, Representation ℂ (G0g D.nd) (Y.sK.Mult μ j),
    (∀ μ j, j < D.R.m → ∀ g x, Y.sK.io μ j (act μ (j + 1) g x) = act μ j g (Y.sK.io μ j x)) ∧
    (∀ μ g x, Y.sK.multZero μ (act μ 0 g x) = Y.actEE g (Y.sK.multZero μ x)) ∧
    (∀ μ g x, Y.sK.multTop μ (act μ D.R.m g x) = Y.actAmb μ g (Y.sK.multTop μ x))
def ThetaEquivarianceCond (Y : Prov D X) : Prop :=
  ∀ μ, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ g x, Y.thK μ j ((Y.MtK μ j).act g x) = (Y.MjK j).act g (Y.thK μ j x)
def IdempotentGoodTypeCond (Y : Prov D X) : Prop :=
  ∃ (Pi : Type) (sp : Pi → Submodule ℂ Y.EEK)
    (sup : Pi → ∀ k : Fin 2, D.nd.PlG k → Polynomial (ZMod (D.host.g k))),
    (⨆ P ∈ {P | D.ntypes.goodTuple (sup P)}, sp P) = ⊤ ∧
    ∀ P k v (f : Polynomial (ZMod (D.host.g k))),
      (∃ F ∈ sp P, Y.actEE.asAlgebraHom (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F ≠ 0) → sup P k v = f
section GoodType
local instance factG (D : D7) (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroG (D : D7) (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
namespace Ten
def ESer (D : D7) (kv : Σ k : Fin 2, D.nd.PlG k) (p : Fin D.R.r → ZMod (D.host.g kv.1)) :
    MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :=
  D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf p)
def goodVec (D : D7) (p : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), Fin D.R.r → ZMod (D.host.g kv.1)) : Prop :=
  D.ntypes.goodTuple (fun k v => Formalism.CyclotomicNorms.monicOf (p ⟨k, v⟩))
end Ten
end GoodType
def IsLevelIn (Y : Prov D X) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (S : RowSide D EE) (P : Pair D.what₂.LL (G0g D.nd)) (j : S.RR.V →ₗ[D.what₂.LL] Y.sK.RR.V)
    (aE : EE →ₗ[ℂ] Y.EEK) (aA : ∀ μ, S.Amb μ →ₗ[ℂ] Y.sK.Amb μ) : Prop :=
  (∀ x, ‖aE x‖ ^ 2 = (Nat.card P.H : ℝ) * ‖x‖ ^ 2) ∧
  (∀ μ y, ‖aA μ y‖ ^ 2 = (Nat.card P.H : ℝ) * ‖y‖ ^ 2) ∧
  (∀ μ y, aE (S.iota μ y) = Y.sK.iota μ (aA μ y)) ∧
  (∀ μ x, aA μ (S.thetaUp μ x) = Y.sK.thetaUp μ (aE x)) ∧
  (∀ μ z y, aA μ (S.cen μ z y) = Y.sK.cen μ z (aA μ y)) ∧
  ∀ x, aE (S.jEE x) = Y.sK.jEE (j x)
def LevelIn (Y : Prov D X) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (S : RowSide D EE) (P : Pair D.what₂.LL (G0g D.nd)) (j : S.RR.V →ₗ[D.what₂.LL] Y.sK.RR.V) : Prop :=
  ∃ (aE : EE →ₗ[ℂ] Y.EEK) (aA : ∀ μ, S.Amb μ →ₗ[ℂ] Y.sK.Amb μ), IsLevelIn Y S P j aE aA
def adm1_alt (Y : Prov D X) : Prop :=
  ∃ (aE0 : D.what₂.EE0 →ₗ[ℂ] Y.EEK) (aA0 : ∀ μ, X.s.Amb μ →ₗ[ℂ] Y.sK.Amb μ)
    (aEs : D.what₂.EE →ₗ[ℂ] Y.EEK) (aAs : ∀ μ, (RowSide.sharp D).Amb μ →ₗ[ℂ] Y.sK.Amb μ),
    IsLevelIn Y X.s Y.P0 Y.j0 aE0 aA0 ∧ IsLevelIn Y (RowSide.sharp D) Y.Ps Y.js aEs aAs ∧
    ∀ σ, aEs (D.what₂.onb σ) ∈ Submodule.span ℂ
      {z | ∃ (g : G0g D.nd) (σ0 : Fin D.what₂.D0), D.what₂.ft0 σ0 = D.what₂.ft σ ∧
        z = Y.actEE g (aE0 (D.what₂.onb0 σ0))}
def frg (D : D7) : ℝ := (D.R.f : ℝ) * D.R.r / (min (D.host.g 0) (D.host.g 1) : ℕ)
def nbar (D : D7) : ℝ := ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) ^ (D.R.f * D.R.k)
def LabTie (Y : Prov D X) (lab : Y.T.S → ∀ k : Fin 2, D.nd.PlG k → Polynomial (ZMod (D.host.g k))) : Prop :=
  ∀ s (g : G0g D.nd), D.what₂.embLL ((eS Y.T s).coeff g) =
    ∏ kv : (Σ k : Fin 2, D.nd.PlG k), (D.ntypes.eSer kv.1 (lab s kv.1 kv.2)).coeff (g kv)
def adm3_alt (Y : Prov D X) : Prop :=
  ∃ lab, LabTie Y lab ∧ ∀ s, D.ntypes.goodTuple (lab s)
def LocalMultiplicityFactor (Y : Prov D X) : Prop :=
  ∀ lab, LabTie Y lab → ∃ n0 nSh : Y.T.S → (Σ k : Fin 2, D.nd.PlG k) → ℕ,
    (∀ s, nS Y.T Y.P0 s = ∏ kv, n0 s kv) ∧ (∀ s, nS Y.T Y.Ps s = ∏ kv, nSh s kv) ∧
    ∀ s, D.ntypes.goodTuple (lab s) → ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
      n0 s kv = 1 ∧ (D.R.r ≤ D.host.g kv.1 →
        (D.host.g kv.1 : ℝ) ^ D.R.k * (1 - 1 / (D.host.g kv.1 : ℝ)) ≤ (nSh s kv : ℝ) ∧
        (nSh s kv : ℝ) ≤ (D.host.g kv.1 : ℝ) ^ D.R.k * (1 + (2 * (D.R.r : ℝ) - 1) / (D.host.g kv.1 : ℝ)))
def LevelRatioBound (D : D7) : Prop := 4 * D.R.f * D.R.r ≤ min (D.host.g 0) (D.host.g 1)
def PointsLemma (Y : Prov D X) (C : ℝ) : Prop :=
  ∀ lab, LabTie Y lab → ∀ s, D.ntypes.goodTuple (lab s) →
    nS Y.T Y.P0 s = 1 ∧ |(nS Y.T Y.Ps s : ℝ) - nbar D| ≤ C * frg D * nbar D
def RowMultiplicityBound (D : D7) (C : ℝ) : Prop := Formalism.BasicNotions.Lemma3 D C
def LatticeChainWithoutLast (Y : Prov D X) : Prop :=
  ∀ lab, LabTie Y lab → ∀ s, D.ntypes.goodTuple (lab s) → nS Y.T Y.P0 s = 1
def ExactRowOccurrence (D : D7) : Prop := ∀ π, 0 < D.what₂.nRows0 π
def RowTensorMultiplicity (Y : Prov D X) : Prop :=
  ∃ (lab : D.what₂.FT → Y.T.S) (mult : D.what₂.FT → ℕ), (∀ π, 0 < mult π) ∧
    (∀ π, D.what₂.nRows π = nS Y.T Y.Ps (lab π) * mult π) ∧
    (∀ π, D.what₂.nRows0 π = nS Y.T Y.P0 (lab π) * mult π) ∧
    ∀ π π', (∀ k, D.nd.lab k π = D.nd.lab k π') → lab π = lab π'
def LevelTie (Y : Prov D X) (RP : HLat D.what₂.LL) (j : RP.V →ₗ[D.what₂.LL] Y.RK.V)
    (P : Pair D.what₂.LL (G0g D.nd)) : Prop :=
  Function.Injective j ∧ LinearMap.range j = LinearMap.range (Y.rho.asAlgebraHom (eps P)) ∧
  (∀ x ∈ RP.L, j x ∈ Y.RK.L) ∧
  (∃ n : ℕ, n ∣ Fintype.card (G0g D.nd) ∧
    ∀ y ∈ cut Y.RK Y.rho (eps P) Y.RK.L, ∃ x ∈ RP.L, j x = ((n : ℕ) : D.what₂.LL) • y) ∧
  ∃ c : ℝ, 1 ≤ c ∧ c ≤ (Fintype.card (G0g D.nd) : ℝ) ∧ ∀ v x,
    Formalism.HermitianLatticesTheory.normAt Y.RK.b Y.RK.X v (j x) ^ 2 = c * Formalism.HermitianLatticesTheory.normAt RP.b RP.X v x ^ 2
def RowsExistSmall (X : BaseLevelRowSide D) : Prop := 0 < X.principalHermitianLattice.rank
def GoodTypeGLattice (Y : Prov D X) : Prop :=
  IsGLat Y.RK Y.rho ∧ (∀ g x, Y.sK.jEE (Y.rho g x) = Y.actEE g (Y.sK.jEE x)) ∧
  Y.rho.asAlgebraHom (eG Y.T) = 1 ∧
  LevelTie Y X.principalHermitianLattice Y.j0 Y.P0 ∧ LevelTie Y D.div.RR Y.js Y.Ps
def RowsExistSharp (D : D7) : Prop := 0 < D.what₂.Drows
def ChainConstantSmallLevelCond (X : BaseLevelRowSide D) : Prop := X.BaseLevelSideLevelOneCondition
def Conclusion5 (D : D7) (X : BaseLevelRowSide D) (C : ℝ) : Prop := Formalism.BasicNotions.LemmaT D X C
def GGFromIrreducibility (Y : Prov D X) (C : ℝ) : Prop :=
  RowsExistSmall X → GoodTypeGLattice Y → adm3_alt Y → PointsLemma Y C → Conclusion4a → Conclusion5 D X C
def ChainConstantPassage (D : D7) (X : BaseLevelRowSide D) (C : ℝ) : Prop :=
  |Real.log (kapSharp D) - Real.log X.kap0| ≤ C * (D.R.m : ℝ) * lam0 D
end Record
section Herm
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
def StarIsConj (K : Type) [Field K] [StarRing K] : Prop :=
  ∃ σ0 : K →+* ℂ, ∀ x, σ0 (star x) = star (σ0 x)
def IsCM (z : K) : Prop := ∀ σ : K →+* ℂ, σ (star z) = star (σ z)
def IsConjPlK (w w' : HeightOneSpectrum (𝓞 K)) : Prop := ∀ x : K, vAdd w' x = vAdd w (star x)
def IsHermE (A : HLat K) (e : Module.End K A.V) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K) : Prop :=
  (∀ x y, h y x = star (h x y)) ∧ (∀ x, (∀ y, h x y = 0) → x = 0) ∧ ∀ x y, h (e x) y = h x (e y)
def IsGHerm (A : HLat K) (ρ : Representation K G A.V) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K) : Prop :=
  (∀ x y, h y x = star (h x y)) ∧ (∀ x, (∀ y, h x y = 0) → x = 0) ∧ ∀ g x y, h (ρ g x) (ρ g y) = h x y
def DualInAt (A : HLat K) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K) (M : Submodule (𝓞 K) A.V)
    (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ v : A.V, (∀ a ∈ M, h v a ∈ Set.range (algebraMap (𝓞 K) K)) → ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • v ∈ M
def IsBasisAt (A : HLat K) {d : ℕ} (a : Fin d → A.V) (M : Submodule (𝓞 K) A.V)
    (w w' : HeightOneSpectrum (𝓞 K)) : Prop :=
  LinearIndependent K a ∧ ∀ u ∈ ({w, w'} : Set (HeightOneSpectrum (𝓞 K))),
    LocLe u 0 (Submodule.span (𝓞 K) (Set.range a)) M ∧ LocLe u 0 M (Submodule.span (𝓞 K) (Set.range a))
def GramDetKernelValuation (A : HLat K) (e : Module.End K A.V) (n : ℕ) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K) : Prop :=
  ∀ w w' : HeightOneSpectrum (𝓞 K), IsConjPlK w w' → DualInAt A h A.L w → DualInAt A h A.L w' →
    ∀ (d : ℕ) (a : Fin d → A.V), IsBasisAt A a (cutE A e A.L) w w' →
      vAdd w (Matrix.of fun i j => h (a i) (a j)).det ≤ 2 * (dimE A (1 - e) : ℤ) * vAdd w ((n : ℕ) : K)
def gram_det_kernel_dual_lattice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (A : HLat K) (ρ : Representation K G A.V)
    (h : A.V →ₗ⋆[K] A.V →ₗ[K] K), StarIsConj K → IsGLat A ρ → IsGHerm A ρ h →
    GramDetKernelValuation A (ρ.asAlgebraHom (eG T)) (Fintype.card G) h
def gram_det_kernel_base_level : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
    (A : HLat K) (e : Module.End K A.V) (n : ℕ) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K),
    StarIsConj K → IsProj A e n → IsHermE A e h → GramDetKernelValuation A e n h
def IsCMFormE (A : HLat K) (e : Module.End K A.V) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K) : Prop :=
  (∀ i j, IsCM (h (A.b i) (A.b j))) ∧ (∀ i j, IsCM (A.b.repr (e (A.b j)) i)) ∧
  ∀ (v : InfinitePlace K) i j, Formalism.HermitianLatticesTheory.majAt A.b A.X v (A.b i) (A.b j) = v.embedding (h (A.b i) (A.b j))
def IsCMForm (A : HLat K) (ρ : Representation K G A.V) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K) : Prop :=
  (∀ i j, IsCM (h (A.b i) (A.b j))) ∧ (∀ g i j, IsCM (A.b.repr (ρ g (A.b j)) i)) ∧
  ∀ (v : InfinitePlace K) i j, Formalism.HermitianLatticesTheory.majAt A.b A.X v (A.b i) (A.b j) = v.embedding (h (A.b i) (A.b j))
def LamStar (A : HLat K) (e : Module.End K A.V) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K)
    (U : Submodule K A.V) (y : A.V) : Prop :=
  y ∈ LinearMap.range e ∧ (∀ u ∈ U, h y u = 0) ∧
  ∀ m ∈ cutE A e A.L, h y m ∈ Set.range (algebraMap (𝓞 K) K)
def IsValG (A : HLat K) (e : Module.End K A.V) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K)
    (U : Submodule K A.V) (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : Prop :=
  ∃ w', IsConjPlK w w' ∧ ∃ (d : ℕ) (y : Fin d → A.V), LinearIndependent K y ∧
    (∀ u ∈ ({w, w'} : Set (HeightOneSpectrum (𝓞 K))),
      (∀ i, ∃ s : 𝓞 K, s ∉ u.asIdeal ∧ LamStar A e h U (s • y i)) ∧
      ∀ z, LamStar A e h U z → ∃ s : 𝓞 K, s ∉ u.asIdeal ∧
        s • z ∈ Submodule.span (𝓞 K) (Set.range y)) ∧
    n = - vAdd w (Matrix.of fun i j => h (y i) (y j)).det
def L7 (A : HLat K) (e : Module.End K A.V) (n : ℕ) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K) : Prop :=
  ∀ U : Submodule K A.V, U ≤ LinearMap.range e →
    (∀ w k, IsValG A e h U w k →
      k ≤ ((dimE A e : ℤ) - (Module.finrank K U : ℤ)) * vAdd w ((n : ℕ) : K)) ∧
    (∀ γ : HeightOneSpectrum (𝓞 K) → ℤ, (∀ w, IsValG A e h U w (γ w)) →
      degL A (cutE A e A.L ⊓ U.restrictScalars (𝓞 K)) - degL A (cutE A e A.L) ≤
        ∑ᶠ w, lw K w * (γ w : ℝ)) ∧
    (∀ φ ∈ A.dualL, (∀ u ∈ U, φ u = 0) →
      ∀ m ∈ cutE A e A.L, φ m ∈ Set.range (algebraMap (𝓞 K) K))
def division_rows_rational_lattice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K] [IsGalois ℚ K]
    (G : Type) [Group G] [Fintype G] (T : GoodSet K G) (A : HLat K) (ρ : Representation K G A.V)
    (h : A.V →ₗ⋆[K] A.V →ₗ[K] K), StarIsConj K → IsGLat A ρ → IsGHerm A ρ h → IsCMForm A ρ h →
    (∀ w, DualInAt A h A.L w) → L7 A (ρ.asAlgebraHom (eG T)) (Fintype.card G) h
def division_rows_base_level : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K] [IsGalois ℚ K]
    (A : HLat K) (e : Module.End K A.V) (n : ℕ) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K),
    StarIsConj K → IsProj A e n → IsHermE A e h → IsCMFormE A e h →
    (∀ w, DualInAt A h A.L w) → L7 A e n h
end Herm
section Whole
variable {D : D7} {X : BaseLevelRowSide D}
def ConclusionC : Prop :=
  projection_sandwich_lattice ∧ MassRatio₂ ∧ kernel_index_full_lattice ∧ gram_det_kernel_dual_lattice ∧ projection_lemma_base_level ∧ gram_det_kernel_base_level ∧ (∃ C4 : ℝ, Conclusion4 C4) ∧ Conclusion6 ∧ BranchingScaling ∧ PairwiseIndependentOrbitPoints ∧ division_rows_rational_lattice ∧ division_rows_base_level ∧
  Conclusion8 ∧ SameFormAllLevels
def PropositionCStatement : Prop := Adm6 → ConclusionC
def AdmA (Y : Prov D X) (C : ℝ) : Prop :=
  IsometricActionCond Y ∧ MultiplicityEquivariance Y ∧ ThetaEquivarianceCond Y ∧ IdempotentGoodTypeCond Y ∧ adm1_alt Y ∧ adm3_alt Y ∧ RowTensorMultiplicity Y ∧ LocalMultiplicityFactor Y ∧ LevelRatioBound D ∧ 8 ≤ C
def AtEveryPlace (Y : Prov D X) (C : ℝ) : Prop :=
  Conclusion1 Y ∧ ExponentBlockSplitting Y ∧ PointsLemma Y C ∧ ThetaUpInV0 D ∧ ThetaUpInV0Small X ∧ ExactRowOccurrence D ∧ RowMultiplicityBound D C
def IntegralityGoodReduction (Y : Prov D X) (C : ℝ) : Prop := AdmA Y C → AtEveryPlace Y C
def KappaDegreeStatement (D : D7) : Prop := SecondSentenceInputs D → ErrorFirstTermSize D
def AdmB (Y : Prov D X) (C : ℝ) : Prop := Adm6 ∧ AdmA Y C ∧ RowsExistSmall X ∧ GoodTypeGLattice Y
def ConclusionB (X : BaseLevelRowSide D) (C : ℝ) : Prop := ConclusionC ∧ Conclusion0 D ∧ Conclusion5 D X C
def SecondFromFirstStatement (Y : Prov D X) (C : ℝ) : Prop := AdmB Y C → ConclusionB X C
def AdmK (Y : Prov D X) (C : ℝ) : Prop := AdmA Y C ∧ RowsExistSharp D ∧ ChainConstantSmallLevelCond X
def KernelFormRational (Y : Prov D X) (C : ℝ) : Prop := AdmK Y C → ChainConstantPassage D X C
def LemmasOneThreeInputs (Y : Prov D X) (C : ℝ) : Prop := SecondSentenceInputs D ∧ AdmA Y C
def admitted (Y : Prov D X) (C : ℝ) : Prop :=
  Adm6 ∧ LemmasOneThreeInputs Y C ∧ RowsExistSmall X ∧ RowsExistSharp D ∧ GoodTypeGLattice Y ∧ ChainConstantSmallLevelCond X
def Conclusion₂ (Y : Prov D X) (C : ℝ) : Prop :=
  ConclusionC ∧ Conclusion0 D ∧ ErrorFirstTermSize D ∧ ThetaUpInV0 D ∧ ThetaUpInV0Small X ∧ ExactRowOccurrence D ∧ RowMultiplicityBound D C ∧ Conclusion5 D X C ∧ ChainConstantPassage D X C ∧
    Conclusion1 Y ∧ ExponentBlockSplitting Y ∧ PointsLemma Y C
def Stmt (Y : Prov D X) (C : ℝ) : Prop := admitted Y C → Conclusion₂ Y C
end Whole
section Family
open Formalism.MainNotions
variable {ε : ℝ}
abbrev ProvF (Fm : FamP ε) : Type 1 :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Prov (Fm.D x i) (Fm.ex x hx i).p0
def familyMultiplicityBoundConst (Fm : FamP ε) (YF : ProvF Fm) (C : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), PointsLemma (YF x hx i) C
def Conclusion3Family (Fm : FamP ε) (YF : ProvF Fm) : Prop := ∃ C : ℝ, familyMultiplicityBoundConst Fm YF C
def familyRowMultiplicity (Fm : FamP ε) : Prop :=
  ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, RowMultiplicityBound (Fm.D x i) C
def familyExactRowOccurrence (Fm : FamP ε) : Prop := ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ExactRowOccurrence (Fm.D x i)
def FamilyRatioTendsZero (Fm : FamP ε) : Prop :=
  ∀ C : ℝ, ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, C * frg (Fm.D x i) ≤ 1 / 3
def familyLemmaFiveWith (Fm : FamP ε) (C : ℝ) : Prop :=
  0 < C ∧ ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    C * frg (Fm.D x i) ≤ 1 / 3 ∧ Conclusion5 (Fm.D x i) (Fm.ex x hx i).p0 C
def SlopeLossFamily (Fm : FamP ε) : Prop := ∃ C : ℝ, familyLemmaFiveWith Fm C
def Adm5F (Fm : FamP ε) (YF : ProvF Fm) : Prop :=
  (∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    RowsExistSmall (Fm.ex x hx i).p0 ∧ GoodTypeGLattice (YF x hx i)) ∧ FamilyRatioTendsZero Fm
def FamilyProportionality (Fm : FamP ε) (YF : ProvF Fm) : Prop :=
  Adm5F Fm YF → (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm3_alt (YF x hx i)) → Conclusion3Family Fm YF → Conclusion4a → SlopeLossFamily Fm
def LemmaFiveLargeConstants (Fm : FamP ε) : Prop := ∃ C0 : ℝ, ∀ C, C0 ≤ C → familyLemmaFiveWith Fm C
def familyChainConstantWith (Fm : FamP ε) (C : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), ChainConstantPassage (Fm.D x i) (Fm.ex x hx i).p0 C
def familyChainConstantPassage (Fm : FamP ε) : Prop := ∃ C : ℝ, familyChainConstantWith Fm C
def FamilyLemmaFiveUniform (Fm : FamP ε) : Prop := ∃ C : ℝ, familyLemmaFiveWith Fm C ∧ familyChainConstantWith Fm C
def familyThetaUpInV0 (Fm : FamP ε) : Prop := ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ThetaUpInV0 (Fm.D x i)
def familyThetaUpInV0Small (Fm : FamP ε) : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaUpInV0Small (Fm.ex x hx i).p0
def Conclusion1Family (Fm : FamP ε) (YF : ProvF Fm) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion1 (YF x hx i) ∧ ExponentBlockSplitting (YF x hx i)
def familySecondSentenceLemmaOne (Fm : FamP ε) : Prop := ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ErrorFirstTermSize (Fm.D x i)
def Adm1aF (Fm : FamP ε) (YF : ProvF Fm) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), IsometricActionCond (YF x hx i) ∧
    MultiplicityEquivariance (YF x hx i) ∧ ThetaEquivarianceCond (YF x hx i) ∧ IdempotentGoodTypeCond (YF x hx i) ∧ adm1_alt (YF x hx i) ∧
    adm3_alt (YF x hx i) ∧ RowTensorMultiplicity (YF x hx i) ∧ LocalMultiplicityFactor (YF x hx i)
def familySecondSentenceInputs (Fm : FamP ε) : Prop := ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, SecondSentenceInputs (Fm.D x i)
def Adm1F (Fm : FamP ε) (YF : ProvF Fm) : Prop := familySecondSentenceInputs Fm ∧ Adm1aF Fm YF
def familySmallScalarCond (Fm : FamP ε) : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), ChainConstantSmallLevelCond (Fm.ex x hx i).p0
def AdmFA (Fm : FamP ε) (YF : ProvF Fm) : Prop := Adm1aF Fm YF ∧ FamilyRatioTendsZero Fm
def ThetaOccurrenceOnFamily (Fm : FamP ε) (YF : ProvF Fm) : Prop :=
  Conclusion1Family Fm YF ∧ familyThetaUpInV0 Fm ∧ familyThetaUpInV0Small Fm ∧ familyExactRowOccurrence Fm ∧ familyRowMultiplicity Fm ∧ Conclusion3Family Fm YF
def FamilyPartAImplication (Fm : FamP ε) (YF : ProvF Fm) : Prop := AdmFA Fm YF → ThetaOccurrenceOnFamily Fm YF
def FamilyPartA (Fm : FamP ε) (_CH : ℝ) : Prop := ∀ YF : ProvF Fm, FamilyPartAImplication Fm YF
def FamilyPartDImplication (Fm : FamP ε) (_CH : ℝ) : Prop := familySecondSentenceInputs Fm → familySecondSentenceLemmaOne Fm
def AdmFB (Fm : FamP ε) (YF : ProvF Fm) : Prop := Adm6 ∧ Adm1aF Fm YF ∧ Adm5F Fm YF
def FamilyConclusionB (Fm : FamP ε) : Prop := ConclusionC ∧ (∀ x (i : Fm.Ix x), Conclusion0 (Fm.D x i)) ∧ LemmaFiveLargeConstants Fm
def FamilyPartBImplication (Fm : FamP ε) (YF : ProvF Fm) : Prop := AdmFB Fm YF → FamilyConclusionB Fm
def FamilyPartB (Fm : FamP ε) (_CH : ℝ) : Prop := ∀ YF : ProvF Fm, FamilyPartBImplication Fm YF
def AdmFK (Fm : FamP ε) (YF : ProvF Fm) : Prop := Adm1aF Fm YF ∧ Adm5F Fm YF ∧ familySmallScalarCond Fm
def FamilyPartKImplication (Fm : FamP ε) (YF : ProvF Fm) : Prop := AdmFK Fm YF → familyChainConstantPassage Fm
def PacketAlongFamilyInClass (Fm : FamP ε) (_CH : ℝ) : Prop := ∀ YF : ProvF Fm, FamilyPartKImplication Fm YF
def FamilyFreeObjectInputs (Fm : FamP ε) (YF : ProvF Fm) : Prop := Adm6 ∧ Adm1F Fm YF ∧ Adm5F Fm YF
def AdmF (Fm : FamP ε) (YF : ProvF Fm) : Prop :=
  Adm6 ∧ Adm1F Fm YF ∧ Adm5F Fm YF ∧ familySmallScalarCond Fm
def ConclusionOnFamily (Fm : FamP ε) (YF : ProvF Fm) : Prop :=
  ConclusionC ∧ (∀ x (i : Fm.Ix x), Conclusion0 (Fm.D x i)) ∧ familySecondSentenceLemmaOne Fm ∧ familyThetaUpInV0 Fm ∧ familyThetaUpInV0Small Fm ∧ familyExactRowOccurrence Fm ∧ familyRowMultiplicity Fm ∧
  LemmaFiveLargeConstants Fm ∧ familyChainConstantPassage Fm ∧ Conclusion1Family Fm YF ∧ Conclusion3Family Fm YF
def ErrorExponentStatement (Fm : FamP ε) (YF : ProvF Fm) : Prop := AdmF Fm YF → ConclusionOnFamily Fm YF
def KudlaFamilyStatement (Fm : FamP ε) (_CH : ℝ) : Prop := ∀ YF : ProvF Fm, ErrorExponentStatement Fm YF
end Family
end Formalism.MainNotions.PrimeDegreeVariant


