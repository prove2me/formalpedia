-- Prove2me | Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFrMulInv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFrMulInv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:32:51.347463+00:00
-- url     : https://prove2.me/theorems/533dd032-557c-55f1-a115-4e08fd91da1a
-- title:
--   Gram Fr Mul Inv
-- statement:
--   Definitions and structural lemmas for Gram Fr Mul Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramFrMulInv.lean

import Mathlib
import Definitions.hex_2c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppAtMul
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff)
open GlobalTheory.FlatVecSum (princ)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory.BigOn.Exp.TupLe.Swap
namespace GlobalTheory.FlipTranslate
open GlobalTheory.ExportSeries.Model (ct)
variable {D : D7}
def gramFr (V : HSp D) (β : GL (Fin V.rank) (Datum.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Datum.EAf D) :=
  ct β.val * V.gram.map (eToEAf D) * β.val
def gramFrInv (V : HSp D) (β : GL (Fin V.rank) (Datum.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Datum.EAf D) :=
  (β⁻¹).val * (V.gram⁻¹).map (eToEAf D) * ct (β⁻¹).val
def diagW (D : D7) (n r : ℕ) (a : D.host.E) : Matrix (Fin n) (Fin n) (Datum.EAf D) :=
  Matrix.diagonal fun k => if k.val < r then 1 else eToEAf D a
def IsFlipElt (V : HSp D) (β : GL (Fin V.rank) (Datum.EAf D)) (r : ℕ) (e : AE D) (a : D.host.E) (g : GA D V) : Prop :=
  SuppAt e V g ∧ toEAf D e • ((β⁻¹).val * (mt V g).map (toEAf D) * β.val) = toEAf D e • (diagW D V.rank r a * gramFr V β)
def conjK (PP : Pl D.host.E) : kP PP →+* kP (conjPl PP) :=
  Ideal.quotientMap (conjPl PP).asIdeal starOHom fun a ha => by
    show starO (starO a) ∈ PP.asIdeal
    rwa [starO_starO]
end GlobalTheory.FlipTranslate


