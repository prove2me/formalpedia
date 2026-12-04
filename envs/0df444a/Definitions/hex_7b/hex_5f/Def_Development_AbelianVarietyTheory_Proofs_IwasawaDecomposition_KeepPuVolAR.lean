-- Prove2me | Definitions.hex_7b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepPuVolAR
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepPuVolAR
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:42:47.205643+00:00
-- url     : https://prove2.me/theorems/7b5f517f-f300-522e-85d1-6bb69af65e4a
-- title:
--   Keep Pu Vol AR
-- statement:
--   Definitions and structural lemmas for Keep Pu Vol AR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KeepPuVolAR.lean

import Mathlib
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ECure
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.ConcreteSettingExists GlobalTheory.Mem GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.SRe.KeepD
variable {D : D7} (Z : New D) {X : HidaSetting D} (Y : Full X)
set_option maxHeartbeats 4000000 in

theorem toTerm_eTT (u u' : D.what₂.Word) (s : TT Y u u') : (eTT Z Y u u' s).toTerm = eRT Z Y u u' s.toTerm := (by with_unfolding_all exact (Eq.refl (eRT Z Y u u' s.toTerm) :))
set_option maxHeartbeats 4000000 in

def eFib (u u' : D.what₂.Word) (t : RT Y u u') : fib Y t ≃ fib (reY Z Y) (eRT Z Y u u' t) :=
  Equiv.subtypeEquiv (eTT Z Y u u') fun s => by
    rw [toTerm_eTT]
    exact (eRT Z Y u u').injective.eq_iff.symm
end GlobalTheory.Mem.SRe.KeepD
namespace GlobalTheory.Mem.SRe
end GlobalTheory.Mem.SRe


