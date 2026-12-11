-- Prove2me | Definitions.hex_5e.hex_b0.Def_MOP_CodeRecognitionAliases
-- name    : MOP_CodeRecognitionAliases
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T16:26:59.5882+00:00
-- url     : https://prove2.me/theorems/5eb06e57-a5e8-58f0-960c-bef16fd805c5

import Definitions.hex_e0.hex_59.Def_MOP_CodeRecognitionInput

noncomputable section

namespace MindUploadOpen.CodeRecognition

def PlanarInput (p : ℕ × ℕ) : Prop :=
  PlanarRecognition p

def PolytopeInput (p : ℕ × ℕ) : Prop :=
  PolytopeRecognition p

def OpenConvexInput (p : ℕ × ℕ) : Prop :=
  OpenConvexRecognition p

end MindUploadOpen.CodeRecognition


