-- Prove2me | Definitions.hex_b5.hex_44.Def_Development_EtaleCohomology_WeilConjectures_LocalVanCut
-- name    : Development_EtaleCohomology_WeilConjectures_LocalVanCut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:24:31.027503+00:00
-- url     : https://prove2.me/theorems/b5445452-8f0f-5bfe-b481-63ecd164ab4e
-- title:
--   Local Van Cut
-- statement:
--   Definitions and structural lemmas for Local Van Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/LocalVanCut.lean

import Definitions.hex_9b.hex_ab.Def_Development_EtaleCohomology_WeilConjectures_GysinSeqCut
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
namespace LateralTheory.EWeil.Gys.LV
open LateralTheory.EWeil LateralTheory.EWeil.Gys
def LowVan : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (P : SPair l r) (c : ℕ) (i n : ℤ), n < 2 * r →
  ∀ x : HZ (l ^ c) i P.j n, x = 0
def PointVan : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (P : SPair l r) (c : ℕ) (i n : ℤ), 2 * r < n →
  ∀ (x : HZ (l ^ c) i P.j n) (t : P.X), ∃ (P' : SPair l r) (f : P'.Hom P),
    t ∈ Set.range f.fX ∧ pullZ _ i f.fX f.fU f.sqU n x = 0
def Glue : Prop := ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (P : SPair l r) (c : ℕ) (i n : ℤ) (x : HZ (l ^ c) i P.j n),
  (∀ t : P.X, ∃ (P' : SPair l r) (f : P'.Hom P), t ∈ Set.range f.fX ∧ pullZ _ i f.fX f.fU f.sqU n x = 0) →
  ∃ (P' : SPair l r) (f : P'.Hom P), Surjective f.fX ∧ pullZ _ i f.fX f.fU f.sqU n x = 0
def SPair.idHom {l r : ℕ} (P : SPair l r) : P.Hom P where
  fX := 𝟙 _
  fZ := 𝟙 _
  fU := 𝟙 _
  etale := inferInstance
  sqZ := IsPullback.of_horiz_isIso ⟨by simp⟩
  sqU := by simp
end LateralTheory.EWeil.Gys.LV


