-- Prove2me | Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokLen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokLen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:46:53.908392+00:00
-- url     : https://prove2.me/theorems/427445ca-55c7-5d16-abc4-6ffbc55ff2a5
-- title:
--   Cok Len
-- statement:
--   Definitions and structural lemmas for Cok Len, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CokLen.lean

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LKGeo.Frame
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} {L : Link D G} {k : Type} [Field k] [CharP k p]
  [PerfectRing k p] {T : Theory p} {red : (Obar p).toSubring →+* k} {r : ℕ} {H : PDivGroup p k}
  {act : D.O → (H ⟶ H)} {rat : ℤ → (H ⟶ H) → Prop} {d : (w : Fin G.m) → GL (Fin G.n) (KQ p (G.Fw w) r)}
def part (fr : Frame L T red r H act rat d) (w : Fin G.m) : Submodule (WittVector p k) (T.M H) :=
  Submodule.span (WittVector p k) (Set.range (fr.B w))
def partF (fr : Frame L T red r H act rat d) (w : Fin G.m) : Submodule (WittVector p k) (T.M H) :=
  Submodule.span (WittVector p k) ((fun x => T.F H x) '' (fr.part w : Set (T.M H)))
def cokLen (fr : Frame L T red r H act rat d) (w : Fin G.m) : ℕ∞ :=
  Module.length (WittVector p k) (fr.part w ⧸ (fr.partF w).comap (fr.part w).subtype)
end GlobalTheory.LKGeo.Frame


