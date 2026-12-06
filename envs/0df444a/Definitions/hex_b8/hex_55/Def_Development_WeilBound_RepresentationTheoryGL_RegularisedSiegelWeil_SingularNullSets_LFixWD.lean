-- Prove2me | Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:50:25.510624+00:00
-- url     : https://prove2.me/theorems/b855aa19-b785-5a01-bdb1-f59c828f5640
-- title:
--   LFix WD
-- statement:
--   Definitions and structural lemmas for LFix WD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixWD.lean

import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_AdelicU_sigR_mem_intLoc
import Theorems.hex_b7.hex_e1.Thm_PositivityTheory_Rg_Rsw_L_LIdemEx_cv_cA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn Filter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7}
def IntS (S : Finset (Pl D)) (a : AE D) : Prop := ∀ v ∉ S, cv D v a ∈ intLoc D.host.F D.host.E v
def OffS (S : Finset (Pl D)) (a : AE D) : Prop :=
  (∀ w, compInf D.host.F D.host.E w a = 0) ∧ (∀ v ∈ S, cv D v a = 0) ∧ IntS S a
variable {S : Finset (Pl D)}
theorem IntS.cA {a : AE D} (ha : IntS S a) : IntS S (cA D a) := fun v hv => by
  rw [LIdemEx.cv_cA]; exact sigR_mem_intLoc _ (ha v hv)
end PositivityTheory.Rg.Rsw.L.LFixW
end


