-- Prove2me | Definitions.hex_61.hex_81.Def_Formalism_LocalToGlobal_Columns_MtRowFrame
-- name    : Formalism_LocalToGlobal_Columns_MtRowFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:40:12.509233+00:00
-- url     : https://prove2.me/theorems/61819ffd-f8e1-5a54-8733-b6b1c1145f18
-- title:
--   Mt Row Frame
-- statement:
--   Definitions and structural lemmas for Mt Row Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtRowFrame.lean

import Definitions.hex_c7.hex_7d.Def_Formalism_LocalToGlobal_Columns_MtRowRep
import Definitions.hex_43.hex_41.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedRowLoc
import Theorems.hex_c7.hex_bb.Thm_Formalism_L2_Col_finTypRep_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions
namespace Formalism.L2.Col
def rowFrameOf (D : D7) (Occ : Set (NG.FinTyp D.host.E D.R.r)) (e : D.what₂.FT ≃ FinTypCls Occ) : Formalism.L2.RowFrame D where
  rep σ := finTypRep Occ (e σ)
  inj _ _ h := e.injective (finTypRep_inj h)
end Formalism.L2.Col


