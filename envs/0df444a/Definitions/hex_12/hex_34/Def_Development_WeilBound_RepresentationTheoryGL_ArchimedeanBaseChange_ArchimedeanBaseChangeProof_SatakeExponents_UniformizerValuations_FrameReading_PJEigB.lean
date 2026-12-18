-- Prove2me | Definitions.hex_12.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PJEigB
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PJEigB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:55:30.629798+00:00
-- url     : https://prove2.me/theorems/1234ee19-e53a-513f-8fc3-50ca871ba10d
-- title:
--   PJEig B
-- statement:
--   Definitions and structural lemmas for PJEig B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/PJEigB.lean

import Definitions.hex_0b.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PairDoubleCosetFiniteSupport
import Definitions.hex_e3.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_RunFinOf
import Definitions.hex_1e.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdIrrEquivOfOrdered
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_60.hex_f1.Thm_GlobalTheory_HullClasses_key
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
namespace PositivityTheory.Rg.BcB.F.Tail.JB
section Gen
variable {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end Gen
section Place
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
def JE (w : Pl E) (ϖ : (w.adicCompletion E)ˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GLw a w × GLw b w) V) (ξa : Fin a → ℂˣ) (ξb : Fin b → ℂˣ) : Prop :=
  ∃ v ∈ GlobalTheory.PRep.fixed ρ (I2 a b w), v ≠ 0 ∧
    ∀ x y, Gap x → Gap y → hkG ρ (I2 a b w) (dc2 w ϖ x y) v = ev2 w ξa ξb x y • v
def x0 (N : ℕ) : Fin N → ℤ := fun i => -(2 * ((i : ℕ) : ℤ))
def probe (w : Pl E) (p : (Fin a → ℂˣ) × (Fin b → ℂˣ)) : Option (Fin a ⊕ Fin b) → ℂ
  | none => ev2 w p.1 p.2 (x0 a) (x0 b)
  | some (Sum.inl i) => ev2 w p.1 p.2 (x0 a + Pi.single i 1) (x0 b)
  | some (Sum.inr j) => ev2 w p.1 p.2 (x0 a) (x0 b + Pi.single j 1)
end Place
section Cls
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
def key {n : ℕ} (P₀ : Pre E n) (w : Pl E) (P : Pre E n) : Fin P₀.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E) :=
  if h : P₀.c = P.c then fun j => P.cls (Fin.cast h j) w else fun j => P₀.cls j w
def Good (Pa : Pre E a) (Pb : Pre E b) (w : Pl E)
    (κ : (Fin Pa.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E)) × (Fin Pb.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E)))
    (p : Pre E a × Pre E b) : Prop :=
  PreEquiv Pa p.1 ∧ PreEquiv Pb p.2 ∧ key Pa w p.1 = κ.1 ∧ key Pb w p.2 = κ.2
def ZS (Pa : Pre E a) (Pb : Pre E b) (w : Pl E) (ϖ : (w.adicCompletion E)ˣ)
    (κ : (Fin Pa.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E)) × (Fin Pb.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E))) :
    Set ((Fin a → ℂˣ) × (Fin b → ℂˣ)) :=
  if h : ∃ p, Good Pa Pb w κ p then {ξ | JEig h.choose.1 h.choose.2 w ϖ ξ.1 ξ.2} else ∅
def fr (w : Pl E) (p : Pre E a × Pre E b) : ℕ := Module.finrank ℂ (GlobalTheory.PRep.fixed (pairAt p.1 p.2 w) (I2 a b w))
def MS (Pa : Pre E a) (Pb : Pre E b) (w : Pl E)
    (κ : (Fin Pa.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E)) × (Fin Pb.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E))) : ℕ :=
  if h : ∃ p, Good Pa Pb w κ p then fr w h.choose else 0
end Cls
end PositivityTheory.Rg.BcB.F.Tail.JB


