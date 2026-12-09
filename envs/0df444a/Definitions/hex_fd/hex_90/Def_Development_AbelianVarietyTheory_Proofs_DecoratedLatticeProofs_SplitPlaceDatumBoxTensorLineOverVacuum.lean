-- Prove2me | Definitions.hex_fd.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumBoxTensorLineOverVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumBoxTensorLineOverVacuum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T17:59:26.38911+00:00
-- url     : https://prove2.me/theorems/fd904f87-1af6-5748-9a51-589a888d54ca
-- title:
--   Split Place Datum Box Tensor Line Over Vacuum
-- statement:
--   Definitions and structural lemmas for Split Place Datum Box Tensor Line Over Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumBoxTensorLineOverVacuum.lean

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_68.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroTargetTensorRowProduct
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Definitions.hex_d3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulHalf
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd withRow)
open GlobalTheory.FinPl.ExtZero (colFun rowFun)
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinPl.BoxDatum
variable {D : D7}
variable {S X T L : HSp D}
def boxMap (o : OrthDec X T L) (S : HSp D) (T₂ : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)) (T₃ : (WO S L → ℂ) →ₗ[ℂ] (WO S L → ℂ)) :
    (WO S X → ℂ) →ₗ[ℂ] (WO S X → ℂ) where
  toFun Φ z := T₃ (fun w => T₂ (fun x => Φ ((o.resT S).symm (x, w))) (o.resT S z).1) (o.resT S z).2
  map_add' Φ Φ' := by
    funext z
    have : (fun w => T₂ (fun x => (Φ + Φ') ((o.resT S).symm (x, w))) (o.resT S z).1) =
        (fun w => T₂ (fun x => Φ ((o.resT S).symm (x, w))) (o.resT S z).1) +
          fun w => T₂ (fun x => Φ' ((o.resT S).symm (x, w))) (o.resT S z).1 := by
      funext w
      exact congrFun (T₂.map_add (fun x => Φ ((o.resT S).symm (x, w))) fun x => Φ' ((o.resT S).symm (x, w))) _
    rw [this, map_add]; rfl
  map_smul' c Φ := by
    funext z
    have : (fun w => T₂ (fun x => (c • Φ) ((o.resT S).symm (x, w))) (o.resT S z).1) =
        c • fun w => T₂ (fun x => Φ ((o.resT S).symm (x, w))) (o.resT S z).1 := by
      funext w
      exact congrFun (T₂.map_smul c fun x => Φ ((o.resT S).symm (x, w))) _
    rw [this, map_smul]; rfl
structure Near (o : OrthDec X T L) (ΛX : AddSubgroup (WO S X)) (ΛT : AddSubgroup (WO S T)) (ΛL : AddSubgroup (WO S L))
    (N : ℕ) : Prop where
  pos : 0 < N
  fst : ∀ t ∈ ΛX, N • (o.resT S t).1 ∈ ΛT
  snd : ∀ t ∈ ΛX, N • (o.resT S t).2 ∈ ΛL
  inl : ∀ u ∈ ΛT, N • (o.resT S).symm (u, 0) ∈ ΛX
  inr : ∀ u ∈ ΛL, N • (o.resT S).symm (0, u) ∈ ΛX
section Slices
variable {o : OrthDec X T L} {ΛX : AddSubgroup (WO S X)} {ΛT : AddSubgroup (WO S T)} {ΛL : AddSubgroup (WO S L)} {N : ℕ}
  {e : AE D}
end Slices
end GlobalTheory.FinPl.BoxDatum
end


