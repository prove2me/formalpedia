-- Prove2me | Definitions.hex_f3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T18:58:20.810903+00:00
-- url     : https://prove2.me/theorems/f3972225-889e-59fa-860f-c1a9789053bb
-- title:
--   Doubling Pair Unfolding Lattice
-- statement:
--   Definitions and structural lemmas for Doubling Pair Unfolding Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairUnfoldingLattice.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExist
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDerivativeExistence
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedFinprodPureTensorAdelicSchwartz
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelArchimedeanExponent
import Definitions.hex_4d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGaussianVacuaSpanOfVacuumEquations
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_4b.hex_d1.Thm_GlobalTheory_SchwartzBox_exists_schwartz_box
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
namespace GlobalTheory.DblPolArch
open scoped Classical
open GlobalTheory.HeisDer GlobalTheory.RealLift GlobalTheory.ThK.PlaneEv
section Gen
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def Dop (a b : κ → mixedEmbedding.mixedSpace F) : SInf F κ →L[ℂ] SInf F κ :=
  LineDeriv.lineDerivOpCLM ℂ (SInf F κ) a -
    (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun x => ((trL b x : ℝ) : ℂ))
def bx (f₁ f₂ : SInf F κ) : SInf F (κ ⊕ κ) :=
  (GlobalTheory.SchwartzBox.exists_schwartz_box f₁ (GlobalTheory.ConjSch.conjSchwartz f₂)).choose
end Gen
section Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
def Dm (M : Model σ X W) (u : Matrix (Fin n) (Fin d) (AE F E)) :
    SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d) :=
  Dop (fun i => evI F ((M.co.e u).1 i)) (fun i => evI F ((M.co.e u).2 i))
def algN (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (τ : ∀ w : InfinitePlace F, EmbOver E w) :
    Submodule ℂ ((Fin n × Fin d → AF F) → ℂ) :=
  Submodule.span ℂ {Φ' | ∃ (f : SInf F (Fin n × Fin d)) (g : (Fin n × Fin d → Af F) → ℂ),
    f ∈ M.Pol ψ τ ∧ g ∈ SB (Fin n × Fin d → Af F) ∧ Φ' = pureA F f g}
def glue (u₁ u₂ : Matrix (Fin n) (Fin d) (AE F E)) : Matrix (Fin n) (Fin (d + d)) (AE F E) :=
  (Matrix.fromCols u₁ u₂).submatrix id finSumFinEquiv.symm
end Model
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d} {W₂ : Spc F E (d + d)} (M : Model σ X W) (M₂ : Model σ X W₂) {ψ : AddChar (AF F) ℂ}
  (τ : ∀ w : InfinitePlace F, EmbOver E w)
  (e : (((Fin n × Fin d ⊕ Fin n × Fin d) → AF F) → ℂ) →ₗ[ℂ] ((Fin n × Fin (d + d) → AF F) → ℂ))
end Main
end GlobalTheory.DblPolArch
end


