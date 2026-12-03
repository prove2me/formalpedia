-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.stable_and_hasWt_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:36.719694+00:00
-- url     : https://prove2.me/submissions/152b37ab-30cd-4ab7-95b8-450c9d92fad7

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_04.hex_2e.Thm_GlobalTheory_ZJ_GenericWt_stab_generic
import Theorems.hex_1b.hex_eb.Thm_GlobalTheory_ZJ_GenericWt_idn_generic
import Theorems.hex_8a.hex_48.Thm_GlobalTheory_ZJ_GenericWt_stab_push
import Theorems.hex_12.hex_6d.Thm_GlobalTheory_ZJ_GenericWt_idn_push
import Theorems.hex_58.hex_c1.Thm_GlobalTheory_ZJ_GenericWt_based_pull
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_ZJ_GenericWt_stable_iff
import Theorems.hex_4e.hex_c1.Thm_GlobalTheory_ZJ_GenericWt_hasWt_zero_iff
import Theorems.hex_7b.hex_47.Thm_GlobalTheory_ZJ_GenericWt_hasWt_single_iff
import Theorems.hex_98.hex_35.Thm_GlobalTheory_LocTriv_stable
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_27.hex_84.Thm_GlobalTheory_ZJ_Charts_kerIs_of_torus
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] (C : Charts G.left) (d : ℕ) (c : Fin d → C.Cl) (Sg : Set (Sp R)) [IsAffineHom (pullback.fst G.hom (Out.jK R))], Dense Sg → C.SplitOn c Sg → ∀ (a) (j : Fin d → C.I), C.Based c a j → ∀ i : splitTorus (Sp (FractionRing R)) (Fin d → ℤ) ⟶ ((Over.pullback (Out.jK R)).obj G), Charts.KerIs (H := ((Over.pullback (Out.jK R)).obj G)) (C.pull (pullback.fst G.hom (Out.jK R))) a j i → (∀ a', Stable i ((C.pull (pullback.fst G.hom (Out.jK R))).W a')) ∧ (∀ a' j', C.wt j' = C.c₀ → HasWt i ((C.pull (pullback.fst G.hom (Out.jK R))).W a') ((C.pull (pullback.fst G.hom (Out.jK R))).r a' j') 0) ∧ ∀ a' j' n, C.wt j' = c n → HasWt i ((C.pull (pullback.fst G.hom (Out.jK R))).W a') ((C.pull (pullback.fst G.hom (Out.jK R))).r a' j') (Pi.single n 1) := by
  intro R _ _ _ G _ _ _ _ _ C d c Sg _ hD hS a j hb i hi
  have hF := isGrpPullback_pullback G (Out.jK R)
  have fib : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧ ∀ T : Over (Sp K),
      (∀ a', Stab C a a' (Over.mk (T.hom ≫ t))) ∧
      (∀ a' j', C.wt j' = C.c₀ → Idn C a a' 1 (C.r a' j') (Over.mk (T.hom ≫ t))) ∧
      ∀ a' j' n, C.wt j' = c n → Idn C a a' (C.r a (j n)) (C.r a' j') (Over.mk (T.hom ≫ t)) := by
    intro x hx
    obtain ⟨K, _, t, _, ht, hc, i', hT⟩ := hS x hx
    have hF' := isGrpPullback_pullback G t
    have hb' := based_pull hF' hb
    have : Smooth ((Over.pullback t).obj G).hom := inferInstanceAs (Smooth (pullback.snd G.hom t))
    have : IsSeparated ((Over.pullback t).obj G).hom := inferInstanceAs (IsSeparated (pullback.snd G.hom t))
    have : QuasiCompact ((Over.pullback t).obj G).hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom t))
    have hk := GlobalTheory.ZJ.Charts.kerIs_of_torus K ((Over.pullback t).obj G) (C.pull (pullback.fst G.hom t)) d c i' a j hc hT hb'
    refine ⟨K, inferInstance, t, ht, fun T => ⟨fun a' => ?_, fun a' j' h => ?_, fun a' j' n h => ?_⟩⟩
    · exact (stab_push hF').1 ((stable_iff hk).1 (hT.stable a') T)
    · refine (idn_push hF' _ _).1 ?_
      rw [map_one]
      exact (hasWt_zero_iff hk _).1 (hT.inv a' j' h) T
    · exact (idn_push hF' _ _).1 ((hasWt_single_iff hk hb' n _).1 (hT.wt a' j' n h) T)
  refine ⟨fun a' => (stable_iff hi).2 fun T => (stab_push hF).2 (stab_generic hb.1 hD (fun x hx => ?_) T),
    fun a' j' h => (hasWt_zero_iff hi _).2 fun T => ?_,
    fun a' j' n h => (hasWt_single_iff hi (based_pull hF hb) n _).2 fun T =>
      (idn_push hF _ _).2 (idn_generic hb.1 hD _ _ (fun x hx => ?_) T)⟩
  · obtain ⟨K, _, t, ht, w⟩ := fib x hx
    exact ⟨K, inferInstance, t, ht, fun T => (w T).1 a'⟩
  · have := (idn_push hF 1 (C.r a' j')).2 (idn_generic hb.1 hD _ _ (fun x hx => by
      obtain ⟨K, _, t, ht, w⟩ := fib x hx
      exact ⟨K, inferInstance, t, ht, fun T => (w T).2.1 a' j' h⟩) T)
    rw [map_one] at this
    exact this
  · obtain ⟨K, _, t, ht, w⟩ := fib x hx
    exact ⟨K, inferInstance, t, ht, fun T => (w T).2.2 a' j' n h⟩
end GlobalTheory.ZJ.GenericWt
