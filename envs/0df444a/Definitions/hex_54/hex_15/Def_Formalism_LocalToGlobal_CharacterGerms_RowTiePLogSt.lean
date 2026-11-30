-- Prove2me | Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:56:29.283677+00:00
-- url     : https://prove2.me/theorems/5415a1ee-393d-4802-9be6-2a01053e0ea4
-- title:
--   Row Tie PLog St
-- statement:
--   Definitions and structural lemmas for Row Tie PLog St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt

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
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
def PoincSt : Prop :=
  ∀ {σ : Type} [Fintype σ] {K : Type} [Field K] [CharZero K] (ω : σ → MvPowerSeries σ K),
    (∀ j l, MvPowerSeries.pderiv K j (ω l) = MvPowerSeries.pderiv K l (ω j)) →
    ∃ g : MvPowerSeries σ K, MvPowerSeries.constantCoeff g = 0 ∧ ∀ j, MvPowerSeries.pderiv K j g = ω j
section Law
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)
theorem coordinate_point_constantCoeff {n : ℕ} (k : Fin n) : ∀ j, constantCoeff (pt C d k j) = 0 := fun j => z0_pt k j
def Mm (j k : Fin d) : PS C 1 d := ev (n := 1) ![pt C d 0, 0] (pderiv C ((1 : Fin 2), k) (G.F j))
def MM : Matrix (Fin d) (Fin d) (PS C 1 d) := Matrix.of fun j k => Mm G j k
def NN : Matrix (Fin d) (Fin d) (PS C 1 d) := (MM G)⁻¹
def evR {n : ℕ} (P : Pt C n d) (hP : ∀ j, constantCoeff (P j) = 0) : PS C 1 d →+* PS C n d :=
  (substAlgHom (hasSubst_ev (z0_1 P hP))).toRingHom
def Jy : Matrix (Fin d) (Fin d) (PS C 2 d) := Matrix.of fun j l => pderiv C ((1 : Fin 2), l) (G.F j)
def Jx : Matrix (Fin d) (Fin d) (PS C 2 d) := Matrix.of fun j l => pderiv C ((0 : Fin 2), l) (G.F j)
end Law
end LogEx
end Formalism.L2.FormalSeriesBounds


