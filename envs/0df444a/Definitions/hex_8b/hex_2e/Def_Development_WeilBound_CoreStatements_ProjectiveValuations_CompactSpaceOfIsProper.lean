-- Prove2me | Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
-- name    : Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:47:41.81817+00:00
-- url     : https://prove2.me/theorems/8b2e0289-7d15-59af-a70b-fd4f107ff503
-- title:
--   Compact Space Of Is Proper
-- statement:
--   Definitions and structural lemmas for Compact Space Of Is Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/CompactSpaceOfIsProper.lean

import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono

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
namespace DifferentiableLines.Cpt
open AlgebraicGeometry CategoryTheory Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
variable {B : Type} (𝒰 : Ultrafilter B)
abbrev K : Type := Germ (𝒰 : Filter B) ℂ
theorem exists_tendsto_of_bdd (f : B → ℂ) (h : ∀ᶠ b in (𝒰 : Filter B), ‖f b‖ ≤ 1) :
    ∃ a, Tendsto f 𝒰 (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map f)
    (le_principal_iff.2 (by
      show ∀ᶠ b in (𝒰 : Filter B), f b ∈ Metric.closedBall (0 : ℂ) 1
      simpa using h))
  exact ⟨a, ha⟩
def V : ValuationSubring (K 𝒰) where
  carrier := {g | ∃ a, g.Tendsto (𝓝 a)}
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    induction g using Germ.inductionOn
    induction h using Germ.inductionOn
    exact ⟨a * b, Tendsto.mul ha hb⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    induction g using Germ.inductionOn
    induction h using Germ.inductionOn
    exact ⟨a + b, Tendsto.add ha hb⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  neg_mem' := by
    rintro g ⟨a, ha⟩
    induction g using Germ.inductionOn
    exact ⟨-a, Tendsto.neg ha⟩
  mem_or_inv_mem' g := by
    induction g using Germ.inductionOn with
    | h f =>
    rcases 𝒰.em (fun b => ‖f b‖ ≤ 1) with h | h
    · exact Or.inl (exists_tendsto_of_bdd 𝒰 f h)
    · refine Or.inr (exists_tendsto_of_bdd 𝒰 f⁻¹ (h.mono fun b hb => ?_))
      rw [Pi.inv_apply, norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 hb).le
theorem tendsto_unique {g : K 𝒰} {a b : ℂ} (ha : g.Tendsto (𝓝 a)) (hb : g.Tendsto (𝓝 b)) : a = b := by
  induction g using Germ.inductionOn
  exact tendsto_nhds_unique (l := (𝒰 : Filter B)) ha hb
theorem tendsto_choose (g : V 𝒰) : (g : K 𝒰).Tendsto (𝓝 (Exists.choose g.2)) := Exists.choose_spec g.2
def st : V 𝒰 →+* ℂ where
  toFun g := Exists.choose g.2
  map_one' := tendsto_unique 𝒰 (tendsto_choose 𝒰 1) tendsto_const_nhds
  map_zero' := tendsto_unique 𝒰 (tendsto_choose 𝒰 0) tendsto_const_nhds
  map_mul' g h := tendsto_unique 𝒰 (tendsto_choose 𝒰 (g * h)) (by
    have ha := tendsto_choose 𝒰 g
    have hb := tendsto_choose 𝒰 h
    generalize Exists.choose g.2 = a at ha
    generalize Exists.choose h.2 = b at hb
    show ((g : K 𝒰) * h).Tendsto _
    generalize (g : K 𝒰) = g at ha
    generalize (h : K 𝒰) = h at hb
    induction g using Germ.inductionOn
    induction h using Germ.inductionOn
    exact Tendsto.mul ha hb)
  map_add' g h := tendsto_unique 𝒰 (tendsto_choose 𝒰 (g + h)) (by
    have ha := tendsto_choose 𝒰 g
    have hb := tendsto_choose 𝒰 h
    generalize Exists.choose g.2 = a at ha
    generalize Exists.choose h.2 = b at hb
    show ((g : K 𝒰) + h).Tendsto _
    generalize (g : K 𝒰) = g at ha
    generalize (h : K 𝒰) = h at hb
    induction g using Germ.inductionOn
    induction h using Germ.inductionOn
    exact Tendsto.add ha hb)
theorem tendsto_st (g : V 𝒰) : (g : K 𝒰).Tendsto (𝓝 (st 𝒰 g)) := tendsto_choose 𝒰 g
def cst : ℂ →+* V 𝒰 where
  toFun a := ⟨((fun _ => a : B → ℂ) : K 𝒰), a, tendsto_const_nhds⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
theorem st_cst (a : ℂ) : st 𝒰 (cst 𝒰 a) = a := tendsto_unique 𝒰 (tendsto_st 𝒰 _) tendsto_const_nhds
instance : IsLocalHom (st 𝒰) := IsLocalHom.of_surjective _ fun a => ⟨_, st_cst 𝒰 a⟩
variable {X : Scheme.{0}} (e : B → (Sp ℂ ⟶ X))
def gm (W : X.Opens) (f : Γ(X, W)) : K 𝒰 := ((fun b => valR (e b) W f : B → ℂ) : K 𝒰)
def gmHom (W : X.Opens) (h : ∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ W) : Γ(X, W) →+* K 𝒰 where
  toFun := gm 𝒰 e W
  map_one' := Germ.coe_eq.2 (h.mono fun _ hb => valR_one _ _ hb)
  map_zero' := Germ.coe_eq.2 (h.mono fun _ hb => valR_zero _ _ hb)
  map_mul' f g := Germ.coe_eq.2 (h.mono fun _ hb => valR_mul _ _ hb f g)
  map_add' f g := Germ.coe_eq.2 (h.mono fun _ hb => valR_add _ _ hb f g)
end DifferentiableLines.Cpt


