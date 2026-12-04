-- Prove2me | Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T21:01:45.342802+00:00
-- url     : https://prove2.me/theorems/71f5b680-97bf-59b2-8c9e-3a1caa1bca5c
-- title:
--   To YIs First Chern Iff
-- statement:
--   Definitions and structural lemmas for To YIs First Chern Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ToYIsFirstChernIff.lean

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Theorems.hex_7b.hex_28.Thm_CrystallineSemistableComparison_B_dd_red
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
namespace CrystallineSemistableComparison.HT
open PAlg Pb
variable {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
variable (l) in

def CrisSurj : Prop := ∀ n, Function.Surjective ((base l).cris n)
def cb (ht : TFil l) (hs : CrisSurj l) : CB l K where
  Λ := Acris l
  R n := (base l).Acr n
  I n := B.JJ false (base l) n
  γ n := B.DD false (base l) n
  κ n := B.κb (okToOC l K) false n
  c n := (base l).cris n
  c_surj := hs
  t := tA l
  ht := ht (base l)
  θ := θA l
  rd n := (base l).red n.le_succ
  rd_dp n := B.dd_red false _ n.le_succ
  rd_κ n := B.red_κb _ false n.le_succ
  rd_c n := B.red_cris _ n.le_succ
variable {K} (ht : TFil l) (hs : CrisSurj l) {M : Model l K}
def toY {r j : ℕ} (x : Fam M r j) : (cb K ht hs).Fam M r j := x
variable (l K)
def LvEx : Prop := ∀ (ht : TFil l) (hs : CrisSurj l), Nonempty (LvSys (cb K ht hs) (Γ := K.fixingSubgroup)
  (fun σ => ACris.galCris (IntermediateField.fixingSubgroupEquiv K σ)) (fun σ => galBase (IntermediateField.fixingSubgroupEquiv K σ))
  (fun σ => (period_ring_base.σC σ.1).toRingHom) fun σ => qC l (period_ring_base.χ σ.1))
def Half2Of : Prop := ∀ ht : TFil l, CrisSurj l → LvEx l K → RhoEx l K → CoEx l K → HomRho l K → HomMu l K → MulRho l K →
  FirstChernHodgeTateCompat l K → KForm → KFin → ∃ γ, Half2 (K := K) ht γ
end CrystallineSemistableComparison.HT


