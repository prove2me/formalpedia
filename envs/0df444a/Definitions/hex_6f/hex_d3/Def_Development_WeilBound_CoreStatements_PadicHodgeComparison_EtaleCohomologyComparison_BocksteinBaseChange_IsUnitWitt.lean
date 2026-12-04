-- Prove2me | Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:02.798529+00:00
-- url     : https://prove2.me/theorems/6fd3778e-c372-5b67-86d3-19d0a64fb21c
-- title:
--   Is Unit Witt
-- statement:
--   Definitions and structural lemmas for Is Unit Witt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/IsUnitWitt.lean

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_55.hex_29.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsPhi
import Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
structure Res (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : Type 1 where
  k : Type
  [field : Field k]
  [char : CharP k l]
  [perf : PerfectRing k l]
  ρ : OK l K →+* k
  surj : Function.Surjective ρ
  s : k →+* Ob l
  hs : ∀ x : OK l K, ‖((PreTilt.untilt (s (ρ x)) - okToOC l K x : OC l) : ℂ_[l])‖ < 1
attribute [instance] Res.field Res.char Res.perf
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def Res.w (r : Res l K) : WittVector l r.k →+* Acris l := (algebraMap (Ainf l) (Acris l)).comp (WittVector.map r.s)
theorem isUnit_witt {k C : Type} [Field k] [CharP k l] [PerfectRing k l] [CommRing C] (g : WittVector l k →+* C) (h : IsUnit (l : C))
    (y : nonZeroDivisors (WittVector l k)) : IsUnit (g y) := by
  obtain ⟨m, b, e⟩ := WittVector.exists_eq_pow_p_mul' y.1 (nonZeroDivisors.coe_ne_zero y)
  rw [e, map_mul, map_pow, map_natCast]
  exact (h.pow m).mul (b.isUnit.map g)
def k₀Lift {k C : Type} [Field k] [CharP k l] [PerfectRing k l] [CommRing C] (g : WittVector l k →+* C) (h : IsUnit (l : C)) :
    Wc.K₀ l k →+* C := IsLocalization.lift (isUnit_witt g h)
def Res.iso (r : Res l K) : Iso l K (Wc.K₀ l r.k) where
  D M j := Wc.D l (B.schFn M.p) r.ρ j
  φ M j := Wc.phiD l (B.schFn M.p) r.ρ j
  pull u hu j := Wc.pullD l r.ρ (B.schMap u hu) j
def ResEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
  Nonempty (Res l K)
end CrystallineSemistableComparison


