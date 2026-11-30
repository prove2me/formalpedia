-- Prove2me | Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:25:52.632536+00:00
-- url     : https://prove2.me/theorems/0e452b7c-e810-59f8-8c6e-9166e837da5d
-- title:
--   HAdapt Gen
-- statement:
--   Definitions and structural lemmas for HAdapt Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HAdaptGen.lean

import Definitions.hex_5d.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdapt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
def colv (c : Idx r k → Idx r k → K) (y : Fin k → Idx r k → K) : Idx r k → Idx r k → K
  | Sum.inr (Sum.inl (Sum.inl i)) => y i
  | Sum.inl a => c (Sum.inl a)
  | Sum.inr (Sum.inl (Sum.inr u)) => c (Sum.inr (Sum.inl (Sum.inr u)))
  | Sum.inr (Sum.inr b) => c (Sum.inr (Sum.inr b))
def ofCols (v : Idx r k → Idx r k → K) : Matrix (Idx r k) (Idx r k) K := fun i j => v j i
section Gen
open Classical in

def coefv (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) (i : Fin k) : Idx r k → K :=
  fun t => if IsW t then 0 else g * o (dlH t) i * (l (dlH t))⁻¹
def nMat (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) : Matrix (Idx r k) (Idx r k) K :=
  ofCols (colv (fun _ => 0) (fun i => coefv o l g i))
def IntO (M : Matrix (Idx r k) (Idx r k) K) : Prop := ∀ i j, M i j ∈ O
end Gen
end PIW.MassDataColumns


