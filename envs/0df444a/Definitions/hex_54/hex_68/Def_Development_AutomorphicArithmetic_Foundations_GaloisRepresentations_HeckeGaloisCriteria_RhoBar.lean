-- Prove2me | Definitions.hex_54.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_RhoBar
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_RhoBar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:39:44.894111+00:00
-- url     : https://prove2.me/theorems/54686d1f-4c30-56a8-8d3f-048e613c7f6b
-- title:
--   Rho Bar
-- statement:
--   Definitions and structural lemmas for Rho Bar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/RhoBar.lean

import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
def CutRec (D : D7) : Prop :=
  ∀ i : D.nd.Loc, ∀ P : D.naut.AV i, D.naut.ptV i P ≠ none →
    ∀ (k : Fin 2), ∀ w ∈ placesOver D.host.E (D.host.g k), UpperTheory.GalS.Nc D.nd D.naut (D.naut.locV i P w)
structure Pre (D : D7) (C : NChoice D) : Prop where
  what₂ : GlobalTheory.NRows.Rows D
  adm : SumRepresentations.admitted D
  Conclusion1 : SumRepresentations.Conclusion1 D
  z : SumRepresentations.ConclusionZ D
  rhoBar : ResidualIrreducibleRankR D
  g3p : AdmissibleThreePrime.LabelDegreeHypotheses D
  weight : GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary.WeightParam D
  block : GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary.BlockCharParam D
  muUnr : GlobalTheory.HubX.MuUnr D
  depthG : GlobalTheory.HubX.DepthZeroG D
  bc : SphericalInertData.Conclusion1 D
  lam : GlobalTheory.NRows.LamUsed D
  c2 : KillingConditions.LocalisationUniqueness D
  large : GlobalTheory.CoefDuty.Large D
  nct : NChTie D C
  trip : GlobalTheory.PtCore.TriplesGood D
  same : GlobalTheory.PtCore.SameTwist D C
  good : GoodFTAll D
def Tie4 (D : D7) : Prop :=
  PairedCharacterCondition.tieChi (D := D) ∧ (∃ Q : PairedCharacterCondition.Pend D, PairedCharacterCondition.admDZ Q ∧ GlobalTheory.Pass.EigSpan Q) ∧ GlobalTheory.Pass.TieInePoly D ∧ GlobalTheory.TypeLeaf.SerLoc D
structure CutD (D : D7) where
  keep : D.nd.Loc → Prop
  Xs : ∀ i, Set (D.nd.X i)
  ne : ∀ i, keep i → (Xs i).Nonempty
def CutD.all (D : D7) : CutD D := ⟨fun _ => True, fun _ => Set.univ, fun _ _ => Set.univ_nonempty⟩
structure CutD.Good {D : D7} (c : CutD D) : Prop where
  keep : ∀ i, c.keep i ↔ (D.nd.Zgood i).Nonempty
  good : ∀ i, ∀ x ∈ D.nd.Zgood i, x ∈ c.Xs i
  theta : ∀ i, ∀ x ∈ D.nd.Z i, x ∈ c.Xs i → x ∈ D.nd.Zgood i
  op : ∀ i, c.keep i → ∃ α : Module.End (D.nd.O i) (D.nd.Mt i),
    (∀ f : D.nd.T i, α * D.nd.act i f = D.nd.act i f * α) ∧
    (∀ x ∈ D.nd.Zgood i, ∀ u ∈ heckeEig (D.nd.T i) (D.nd.act i) x,
      α.baseChange (FractionRing (D.nd.O i)) u = ((D.what₂.restRowsFiniteGroupCard : ℤ) : FractionRing (D.nd.O i)) • u) ∧
    ∀ x, x ∉ c.Xs i → ∀ u ∈ heckeEig (D.nd.T i) (D.nd.act i) x, α.baseChange (FractionRing (D.nd.O i)) u = 0
  nice : ∀ i, c.keep i → ∀ P : D.naut.AV i, ∀ x ∈ c.Xs i, D.naut.ptV i P = some x →
    ∀ (k : Fin 2), ∀ w ∈ placesOver D.host.E (D.host.g k), UpperTheory.GalS.Nc D.nd D.naut (D.naut.locV i P w)
end UpperTheory.GalC


