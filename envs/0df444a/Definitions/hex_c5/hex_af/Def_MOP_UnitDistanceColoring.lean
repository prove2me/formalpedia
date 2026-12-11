-- Prove2me | Definitions.hex_c5.hex_af.Def_MOP_UnitDistanceColoring
-- name    : MOP_UnitDistanceColoring
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T16:17:25.030238+00:00
-- url     : https://prove2.me/theorems/c5afdc8c-ac44-58f2-a468-1dbcae767ac0

import Mathlib

noncomputable section

namespace MindUploadOpen.UnitDistanceColoring

def Colorable (n : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin 2) → Fin n,
    ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = 1 → c x ≠ c y

def ChromaticNumber : ℕ :=
  sInf {n : ℕ | Colorable n}

end MindUploadOpen.UnitDistanceColoring


