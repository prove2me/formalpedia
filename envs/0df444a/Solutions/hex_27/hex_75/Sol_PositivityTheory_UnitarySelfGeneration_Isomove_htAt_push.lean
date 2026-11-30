-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.Isomove.htAt_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:08:27.113489+00:00
-- url     : https://prove2.me/submissions/dd916199-ad63-445b-9bfa-e9fbe6f77afd

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a8.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MvSecValComp
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism
import Theorems.hex_57.hex_1a.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_extends_pull
import Theorems.hex_a8.hex_bb.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_lat_le
import Theorems.hex_2b.hex_4c.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_eta
import Theorems.hex_9f.hex_93.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_pow
import Theorems.hex_fa.hex_f1.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_regAt_le
import Theorems.hex_38.hex_2e.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_secVal_bc
import Theorems.hex_67.hex_21.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_secVal_comp
import Theorems.hex_c5.hex_4e.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.Isomove
open PositivityTheory.UnitarySelfGeneration.Isomove
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
  {g : X ⟶ X'} {ψ : G.left ⟶ G'.left} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω ⟶ X'}
  {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.UnitarySelfGeneration.Isomove
theorem _root_.solution (hψ : IsGrpPullback G G' g ψ) (fg : f ≫ g = 𝟙 _) (gf : g ≫ f = 𝟙 _)
    (φψ : φ ≫ ψ = 𝟙 _) (ψφ : ψ ≫ φ = 𝟙 _) (hξ : ξ' ≫ f = ξ)
    {M : LieModel G ξ V} {M' : LieModel G' ξ' V} (hM : ∀ e, (M.pt e).left ≫ ψ = (M'.pt e).left)
    {L : LB G.left} {L' : LB G'.left} {n : ℕ}
    (hW : ∀ (k : Type) [Field k] (z' : Sp k ⟶ X') (z : Sp k ⟶ X), z' ≫ f = z →
      ∀ (a' b' : Over.mk z' ⟶ G') (a b : Over.mk z ⟶ G) (c : kˣ), a'.left ≫ φ = a.left → b'.left ≫ φ = b.left →
      Out.WeilIs G L n a b (unitOn c) → Out.WeilIs G' L' n a' b' (unitOn c))
    (q' : Cpt ξ') (q : Cpt ξ) (hq : f q'.1 = q.1) (x' : Over.mk ξ' ⟶ G') (x : Over.mk ξ ⟶ G)
    (hx : x'.left ≫ φ = x.left) (w : Module.Dual Ω V) (hw : M'.IsHTAt L' n x' q' w) : M.IsHTAt L n x q w := by
  have hgq : g q.1 = q'.1 := by
    rw [← hq, ← Scheme.Hom.comp_apply, fg]
    rfl
  have hξg : ξ ≫ g = ξ' := by rw [← hξ, Category.assoc, fg, Category.comp_id]
  have hreg : regAt ξ' q' ≤ regAt ξ q := mv_regAt_le (f := g) hξg q q' hgq
  have hx' : x'.left = x.left ≫ ψ := by rw [← hx, Category.assoc, φψ, Category.comp_id]
  obtain ⟨hw0, W', s', hηW', htor', hext'⟩ := hw
  refine ⟨?_, ψ ⁻¹ᵁ W', ψ.app W' s', ?_, ?_, ?_⟩
  · intro e he
    exact hreg (hw0 e (lat_le hψ fg hξ hM q' q hq e he))
  · rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, mv_eta hψ, Scheme.Hom.comp_apply, hgq]
    exact hηW'
  · intro k _ _ i xk g0 c h hxk hpow hweil
    have hz : (spMap i ≫ ξ) ≫ g = spMap i ≫ ξ' := by rw [Category.assoc, hξg]
    have hz' : (spMap i ≫ ξ') ≫ f = spMap i ≫ ξ := by rw [Category.assoc, hξ]
    have comm : ∀ a : Over.mk (spMap i ≫ ξ) ⟶ G, (a.left ≫ ψ) ≫ G'.hom = (Over.mk (spMap i ≫ ξ')).hom := by
      intro a
      rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w a]
      simpa using hz
    let xk' : Over.mk (spMap i ≫ ξ') ⟶ G' := Over.homMk (xk.left ≫ ψ) (comm xk)
    let g0' : Over.mk (spMap i ≫ ξ') ⟶ G' := Over.homMk (g0.left ≫ ψ) (comm g0)
    have hback : ∀ a : Over.mk (spMap i ≫ ξ) ⟶ G, (a.left ≫ ψ) ≫ φ = a.left := by
      intro a
      rw [Category.assoc, ψφ, Category.comp_id]
    have hweil' := hW k (spMap i ≫ ξ') (spMap i ≫ ξ) hz' xk' g0' xk g0 c (hback xk) (hback g0) hweil
    have hxk' : xk'.left = spMap i ≫ x'.left := by
      show xk.left ≫ ψ = _
      rw [hx', hxk, Category.assoc]
    have hpow' : g0' ^ n = 1 := mv_pow hψ hz (a' := g0) (a := g0') rfl hpow
    have h' : ⊤ ≤ g0'.left ⁻¹ᵁ W' := by
      show ⊤ ≤ (g0.left ≫ ψ) ⁻¹ᵁ W'
      rw [Scheme.Hom.comp_preimage]
      exact h
    rw [← htor' k i xk' g0' c h' hxk' hpow' hweil']
    exact mv_secVal_comp g0.left ψ g0'.left rfl W' s' h h'
  · intro e v hv h
    obtain ⟨σ, h1, h2, -⟩ := mv_stalk hξ q' q hq
    obtain ⟨v', hv', hvl⟩ := extends_pull hψ fg hξ hM q' q σ h1 h2 e v hv
    have hh : ⊤ ≤ (spMap (dualMap σ) ≫ v.left) ⁻¹ᵁ (ψ ⁻¹ᵁ W') := fun p _ => h trivial
    have h' : ⊤ ≤ v'.left ⁻¹ᵁ W' := by
      rw [hvl]
      exact fun p _ => hh trivial
    obtain ⟨r, hr, hwe⟩ := hext' e v' hv' h'
    refine ⟨r, hreg hr, ?_⟩
    rw [hwe]
    congr 1
    have hcomp : (spMap (dualMap σ) ≫ v.left) ≫ ψ = v'.left := by
      rw [hvl]
      exact Category.assoc _ _ _
    have e1 := mv_secVal_comp (spMap (dualMap σ) ≫ v.left) ψ v'.left hcomp W' s' hh h'
    have e2 := mv_secVal_bc (dualMap σ) v.left (spMap (dualMap σ) ≫ v.left) rfl (ψ ⁻¹ᵁ W') (ψ.app W' s') h hh
    have hs : secVal v'.left W' h' s' = dualMap σ (secVal v.left (ψ ⁻¹ᵁ W') h (ψ.app W' s')) := e1.symm.trans e2
    rw [hs, ← h2]
    simp [dualMap]
end PositivityTheory.UnitarySelfGeneration.Isomove
