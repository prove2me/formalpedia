-- Prove2me | Definitions.hex_ac.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLocJacHyp
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLocJacHyp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:45:23.197411+00:00
-- url     : https://prove2.me/theorems/acffefaf-4690-527d-b356-ee96fa4f71bd
-- title:
--   Mass Data XLoc Jac Hyp
-- statement:
--   Definitions and structural lemmas for Mass Data XLoc Jac Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXLocJacHyp.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.LocVol.LJP
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol
open scoped TensorProduct
def DiagProp : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (w : D.what₂.Word) (v : PlX X),
    TFv X w v = Matrix.diagonal (fun i : Fin (D.R.rS + 1) =>
      if i = Fin.last D.R.rS then -((Tw w : ℕ) : Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E) else 0)
def HermProp : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (w : D.what₂.Word) (v : PlX X),
    TFv X w v ∈ HermR (Fv X.B.I.F v) X.B.I.cm.sig (D.R.rS + 1)
def IntProp : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (v : PlX X),
    TypAt X v → (gAt X v : ℤ) ∣ ((Tw u : ℤ) - Tw u') →
      ∀ i j, (TFv X u' v i j - TFv X u v i j) *
        sc (E := X.B.I.E) v ((gAt X v : Fv X.B.I.F v))⁻¹ ∈ OEv (E := X.B.I.E) v
end Formalism.L2.SG.LocVol.LJP


