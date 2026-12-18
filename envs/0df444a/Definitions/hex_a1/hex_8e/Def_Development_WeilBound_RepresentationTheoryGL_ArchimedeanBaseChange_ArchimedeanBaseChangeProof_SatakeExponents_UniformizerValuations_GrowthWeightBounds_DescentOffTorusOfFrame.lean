-- Prove2me | Definitions.hex_a1.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_DescentOffTorusOfFrame
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_DescentOffTorusOfFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:31.992523+00:00
-- url     : https://prove2.me/theorems/a18e72fa-e0ad-58e9-b265-6c48952cee42
-- title:
--   Descent Off Torus Of Frame
-- statement:
--   Definitions and structural lemmas for Descent Off Torus Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/GrowthWeightBounds/DescentOffTorusOfFrame.lean

import Definitions.hex_11.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_InstIPSFB
import Definitions.hex_a2.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_TBound
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.Desc PositivityTheory.AutomorphicGaloisHodgeTate.D
namespace PositivityTheory.Rg.BcB.F.FrE
attribute [local instance] borelG borelF borelA borelH GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section Frame
variable {hR : Rd.ReadLimit} {π : CuspSub E n} {Z T₀ : Finset (Pl E)} {F₀ : Frame0 hR π} (F : RunFrame F₀ Z T₀)
def pP : F.Γ → ℂ
  | .inl _ => 1
  | .inr (.inl x) => F.dval x
  | .inr (.inr x) => twTr (F₀.τ x.1.1).ρ (GlobalTheory.LFun.KGL x.1.1 n) (GlobalTheory.LFun.KGL x.1.1 n)
      (Tj ℂ n (Ov E x.1.1) (F.d.ϖ x.1.1 : x.1.1.adicCompletion E) x.2.1) LinearMap.id
def pL (p : F.Γ × Bool) : ℂ := if p.2 then starRingEnd ℂ (pP F p.1) else pP F p.1
abbrev JU : Type := {j : F.fam.ι // ∀ w ∈ F.d.B, locOp (F.fam.σ j w) (F.d.KU w) (F.d.gU F.m w) ≠ 0}
def VV (i : F₀.C.ι) : Submodule ℂ (F.B i).Hb :=
  if h : i = F₀.i₀ then (piG (F₀.A i).D ((h ▸ F₀.a₀ : F₀.C.a i = n).symm ▸ π) (F.B i).I)ᗮ else ⊤
def tup (x : F.Γ) : Tup (fun i => (F.B i).Hb) (JU F) := (fun i => (F.g x i).op, fun j => (F.ug x).p F.fam j.1, pP F x)
def XX (i : F₀.C.ι) : (F.B i).Hb →L[ℂ] (F.B i).Hb := (F.β i).op ^ F.m
def PiTermAt : Prop := (∀ i j, FinOnG (F₀.A F₀.i₀).D.μ F₀.π' ((F.t₁ F₀.i₀).Φ i j)) ∧ ∃ c : ℂ, c ≠ 0 ∧
  ∀ ws : List (List (F.Γ × Bool)), ws ≠ [] → ∃ t, TwTrG (F₀.A F₀.i₀).D.μ F₀.π' (trM (tw F F₀.i₀ ws).Φ (MM F F₀.i₀)) t ∧
    BGen.sc (ws.map (bw F F₀.i₀)).flatten * t = c * (ws.flatten.map (pL F)).prod
def Out : Prop := ∃ σ : Submodule ℂ (UA E n → ℂ), IsAutRepU σ ∧
  (∀ φ : E →+* ℂ, ∃ lam, HasWeightAt σ φ lam ∧ π.HasInfChar φ (infOfWeight lam)) ∧
  (∀ w, IsSplitAt w → ∀ τ, π.IsLocComp w τ → Comp σ w τ) ∧ (∀ w, ¬ IsSplitAt w → w ∉ F.d.T → IsUnramU σ w) ∧
  ∀ w ∈ F.d.T, ∀ (b : GLw n w) (ϖ : (w.adicCompletion E)ˣ), IsWitt n w b → IsUnifAt ϖ → ∃ β, IsExtOf2 π w β ∧ ExtExp σ w b ϖ β
end Frame
def Hyp (π : CuspSub E n) : Prop := (CG.mk π).IsRegAlg ∧ GlobalTheory.ContraPair.PolarizedPair π (GlobalTheory.GalOfCusp.quadChar E ^ n) ∧
  (∀ w, ¬ IsSplitAt w → ∃ B, (CG.mk π).HasSat w B) ∧ InertBC π
def All (P : ∀ (hR : Rd.ReadLimit) (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : CuspSub E n)
    (Z T₀ : Finset (Pl E)) (F₀ : Frame0 hR π), RunFrame F₀ Z T₀ → Prop) : Prop :=
  ∀ (hR : Rd.ReadLimit) (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n → ∀ π : CuspSub E n,
    Hyp π → ∀ (Z T₀ : Finset (Pl E)) (F₀ : Frame0 hR π) (F : RunFrame F₀ Z T₀), P hR E n π Z T₀ F₀ F
def FrameEx0 : Prop := ∀ (hR : Rd.ReadLimit) (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n →
  ∀ π : CuspSub E n, Hyp π → Nonempty (Frame0 hR π)
def FrameEx : Prop := ∀ (hR : Rd.ReadLimit) (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n →
  ∀ π : CuspSub E n, Hyp π → ∀ (F₀ : Frame0 hR π) (Z T₀ : Finset (Pl E)), Disjoint T₀ Z → (∀ w ∈ T₀, ¬ IsSplitAt w) →
    Nonempty (RunFrame F₀ Z T₀)
def FrameOk : Prop := All fun _ _ _ _ _ _ _ _ _ _ F => F.Struct
def Identity : Prop := All fun _ _ _ _ _ _ _ _ _ _ F => F.Struct → WordIdAt F
def PiTerm : Prop := All fun _ _ _ _ _ _ _ _ _ _ F => F.Struct → PiTermAt F
def ClassProj : Prop := All fun _ _ _ _ _ _ _ _ _ F₀ F => ∀ i : F₀.C.ι, IsClosed (VV F i : Set (F.B i).Hb) ∧
  ∀ t : PT (F.B i), t.Ok → (∀ v ∈ VV F i, t.op v ∈ VV F i) ∧ ∀ v ∈ (VV F i)ᗮ, t.op v ∈ (VV F i)ᗮ
def Bound : Prop := All fun _ _ _ _ _ _ _ _ _ _ F => F.Struct → TBound (tup F) (VV F) (XX F)
def BoundOf : Prop := Identity → PiTerm → ClassProj → Bound
def ReadMid : Prop := All fun _ E _ _ _ n π _ _ F₀ F => F.Struct → ∀ i, i ≠ F₀.i₀ → TChar (tup F) (VV F) (XX F) i →
  ∃ D : Pre E n, DOut F₀ F.d D ∧ ¬ IsOne D π
def ReadCompl : Prop := All fun _ E _ _ _ n π _ _ F₀ F => F.Struct → TChar (tup F) (VV F) (XX F) F₀.i₀ →
  ∃ D : Pre E n, DOut F₀ F.d D ∧ ¬ IsOne D π
def URead : Prop := All fun _ _ _ _ _ _ _ _ _ _ F => ∀ j : JU F, (∀ x, (F.ug x).p F.fam j.1 = pP F x) → Out F
end PositivityTheory.Rg.BcB.F.FrE
end


