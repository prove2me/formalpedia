-- Prove2me | Definitions.hex_ae.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevGrp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevGrp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T23:01:52.048279+00:00
-- url     : https://prove2.me/theorems/ae09b636-8235-57e4-9f22-c3895dac60fe
-- title:
--   Exists Lev Grp
-- statement:
--   Definitions and structural lemmas for Exists Lev Grp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevGrp.lean

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT.EtLev.Cmp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {k : Type} [Field k] [IsAlgClosed k] {s : Sp k ⟶ Sp R} {o : Obj b N s} {w0 : Ideal (𝓞 D.F)} {r : ℕ}
section lev
variable {lv : D.La → (𝟙_ (Over (Sp k)) ⟶ o.A)}
end lev
end GlobalTheory.UPel.HT.EtLev.Cmp


