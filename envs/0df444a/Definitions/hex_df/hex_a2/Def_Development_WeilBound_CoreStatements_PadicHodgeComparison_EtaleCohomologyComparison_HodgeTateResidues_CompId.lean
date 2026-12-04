-- Prove2me | Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T21:04:20.66914+00:00
-- url     : https://prove2.me/theorems/dfa2aed1-69f7-5b0a-9ec0-b1c9ea812dd5
-- title:
--   Comp Id
-- statement:
--   Definitions and structural lemmas for Comp Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CompId.lean

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Theorems.hex_c5.hex_13.Thm_CrystallineSemistableComparison_HT_H2_ACo_hom
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
open Classical in

def coL {m : ℕ} (L : Lv Y m) (M : Model l K) (r j : ℕ) : HG (L.QB M) r j →+ ∀ a, Module.Dual K (Hdg M.q a j) →+ ℂ_[l] :=
  if h : ∃ co, IsCo L.γB M.q (L.QB M) L.θ L.tB_mem r j co then h.choose else 0
def idH {m : ℕ} (L : Lv Y m) : LHom L L (RingHom.id _) (fun _ => RingHom.id _) (RingHom.id _) 1 where
  le := le_rfl
  sA := RingHom.id _
  sB := RingHom.id _
  dpA := (DPMorphism.id L.γ).isDPMorphism
  dpB := (DPMorphism.id L.γB).isDPMorphism
  oA _ := rfl
  oB _ := rfl
  ι _ := rfl
  lam _ := rfl
  cris _ _ := rfl
  θ _ := rfl
  cB := 1
  t := (one_mul _).symm
  θc := map_one _
def pullM (Y : CB l K) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n : ℕ) :
    GlobalTheory.LogCris.Mor (Y.L N n) (Y.L M n) (RingHom.id _) :=
  B.crMor (F := B.schFn N.p) (F' := B.schFn M.p) (b := Y.bs n) (b' := Y.bs n) (ht := rfl) (ht' := rfl) (RingHom.id _) rfl
    (DPMorphism.id _).isDPMorphism ((B.schMap u hu).ptK _) fun _ _ _ => rfl
variable (S : ∀ m, Lv Y (m + 1))
open Classical in

def gam {M : Model l K} {r j : ℕ} (x : Y.Fam M r j) : ∀ a, Module.Dual K (Hdg M.q a j) →+ ℂ_[l] :=
  if h : ∃ w, (S r).Rho x w then coL (S r) M r j h.choose else 0
variable {S}
structure Hyp (S : ∀ m, Lv Y (m + 1)) : Prop where
  ex : RhoEx l K
  co : CoEx l K
  hom : HomRho l K
  mu : HomMu l K
  mul : MulRho l K
  c1 : FirstChernHodgeTateCompat l K
  form : KForm
  dn : ∀ m, Nonempty (LHom (S (m + 1)) (S m) (RingHom.id _) (fun _ => RingHom.id _) (RingHom.id _) 1)
namespace Hyp
variable (H : Hyp S) {M : Model l K} (hM : M.Sm)
include H hM
end Hyp
end CrystallineSemistableComparison.HT.H2


