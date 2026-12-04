-- Prove2me | Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:47:35.886781+00:00
-- url     : https://prove2.me/theorems/fbad1e14-6290-50fe-9f01-ff7c39ebf14a
-- title:
--   Geo Tied PGraft
-- statement:
--   Definitions and structural lemmas for Geo Tied PGraft, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GeoTiedPGraft.lean

import Mathlib
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField
namespace GlobalTheory.GeoGraft
variable {D : D7}
def graft (Xg X₀ : DivX D) (iM : ∀ j (c : Xg.Comp j), (X₀.MjH j).V →ₗ[D.what₂.LL] Xg.geo.Fn (Xg.Yv j c))
    (hiM : ∀ j c x, iM j c x ∈ Xg.geo.H0 (Xg.Yv j c) (Xg.Lw j c (DV.kapW D j))) : DivX D :=
  { Xg with
    MjH := X₀.MjH, MjH_good := X₀.MjH_good, jM := X₀.jM, jM_basis := X₀.jM_basis, jM_lat := X₀.jM_lat
    MjLat_sub := X₀.MjLat_sub, jM_metric := X₀.jM_metric
    Qp := X₀.Qp, degreeZero_partial_set_empty := X₀.degreeZero_partial_set_empty, Qp_muAt := X₀.Qp_muAt, Qp_g := X₀.Qp_g
    QPl := X₀.QPl, finQ := X₀.finQ, qv := X₀.qv, qv_gt := X₀.qv_gt, qv_char := X₀.qv_char
    nu := X₀.nu, nu_ne := X₀.nu_ne, nu_abs := X₀.nu_abs, ZQ := X₀.ZQ, quotientLocalValueFirst := X₀.quotientLocalValueFirst, typeDim := X₀.typeDim
    iMj := iM, iMj_mem := hiM
    logLam := X₀.logLam, logLam_base := X₀.logLam_base
    kapR := X₀.kapR, kapR_pos := X₀.kapR_pos, kapR_conj := X₀.kapR_conj }
def Keeps (X X₀ : DivX D) : Prop := ∃ Xg iM hiM, X = graft Xg X₀ iM hiM
def GeoOver (Q : DivX D → Prop) (X₀ : DivX D) : Prop :=
  ∃ (X : DivX D) (inK : X.Lev → ℕ → Prop), Keeps X X₀ ∧ GeoTiedP X inK ∧ Q X
end GlobalTheory.GeoGraft


