-- Prove2me | Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- name    : Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:41:05.45363+00:00
-- url     : https://prove2.me/theorems/3c605f76-713f-4a4b-9f21-3379d70e8697
-- title:
--   Lattice Systems
-- statement:
--   Definitions and structural lemmas for Lattice Systems, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_af.Thm_Formalism_GradedWeylDivisibility_blockActTensor
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
section Prod
variable (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
end Prod
def extS {V n : ℕ} (e : Fin V ↪ Fin n) (σ : Fin V → Slot) : Fin n → Slot :=
  Function.extend e σ (fun _ => Slot.base)
def RestWalk (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) (Dd : ℕ)
    (κ : Fin G.P.nV → ℝ) : Prop :=
  ∃ L : (Fin G.P.nV → Slot) → Submodule G.O G.Fn,
    L (fun _ => Slot.base) = G.Mna ∧
    (∀ σ, ∀ v ∈ VV, L (Function.update σ v Slot.base) ≤ L (Function.update σ v Slot.ball)) ∧
    (∀ σ, ∀ v ∈ VV, L (Function.update σ v Slot.dual) ≤ L (Function.update σ v Slot.base)) ∧
    (∀ σ, ∀ v ∈ VV, ∀ x ∈ L (Function.update σ v Slot.ball),
      G.P.w ^ t v • x ∈ L (Function.update σ v Slot.base)) ∧
    (∀ σ, ∀ v ∈ VV, ∀ x ∈ L (Function.update σ v Slot.base),
      G.P.w ^ t v • x ∈ L (Function.update σ v Slot.dual)) ∧
    (∀ σ, ∀ v ∈ VV, ∀ x ∈ L (Function.update σ v Slot.ball),
      G.yv v x ∈ L (Function.update σ v Slot.dual)) ∧
    (∀ B : Finset (Fin G.P.nV), B ⊆ VV → B.Nonempty →
      ∃ C : Finset G.Fn, (↑C : Set G.Fn) ⊆ L (vertexLabel B) ∧
        (C.card : ℝ) ≤ (∏ v ∈ B, κ v) * (G.dna : ℝ) ∧
        ∀ x ∈ L (vertexLabel B), (p : G.O) ^ (Dd + 1) • x ∈
          (⨆ v ∈ B, Submodule.span G.O
            (G.yv v '' (L (Function.update (vertexLabel B) v Slot.ball) : Set G.Fn))) ⊔
            Submodule.span G.O (↑C : Set G.Fn))
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
theorem ef_edges_finite_gen {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] (p n' r k : ℕ)
    (hfin : Finite (W ⧸ Ideal.span {(p : W)})) (L : Submodule W (Fin k → Qq)) :
    {L'' : Submodule W (Fin k → Qq) | IsEdge p n' r ⟨L'', L⟩}.Finite := by
  classical
  by_cases hL : IsLattice W L
  · obtain ⟨g, -, hg⟩ := hL
    have hfg : L.FG := by
      rw [hg]; exact Submodule.fg_span (Set.finite_range _)
    have : Module.Finite W L := Module.Finite.iff_fg.mpr hfg
    set I : Ideal W := Ideal.span {(p : W)} with hI
    have : Module.Finite (W ⧸ I) (↥L ⧸ I • (⊤ : Submodule W L)) :=
      Module.Finite.of_restrictScalars_finite W _ _
    have : Finite (↥L ⧸ I • (⊤ : Submodule W L)) := Module.finite_of_finite (W ⧸ I)
    let f : Submodule W (Fin k → Qq) → Set (↥L ⧸ I • (⊤ : Submodule W L)) :=
      fun A => ((A.comap L.subtype).map (I • (⊤ : Submodule W L)).mkQ : Set _)
    refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
    have key : ∀ A : Submodule W (Fin k → Qq), IsEdge p n' r ⟨A, L⟩ →
        I • (⊤ : Submodule W L) ≤ A.comap L.subtype := by
      intro A hA
      rw [Submodule.smul_le]
      intro a ha x _
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [mul_smul]
      apply Submodule.smul_mem
      show (p : W) • (x : Fin k → Qq) ∈ A
      exact hA.2.2.2.1 x x.2
    intro A hA B hB hAB
    have h1 : (A.comap L.subtype).map (I • (⊤ : Submodule W L)).mkQ =
        (B.comap L.subtype).map (I • (⊤ : Submodule W L)).mkQ := SetLike.coe_injective hAB
    have h2 := congrArg (Submodule.comap (I • (⊤ : Submodule W L)).mkQ) h1
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, sup_eq_right.mpr (key A hA),
      sup_eq_right.mpr (key B hB)] at h2
    have h3 := congrArg (Submodule.map L.subtype) h2
    rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.mpr hA.2.2.1,
      inf_eq_right.mpr hB.2.2.1] at h3
    exact h3
  · convert Set.finite_empty
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => hL h.2.1
section PlacesLevel
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
theorem ef_places_finite (v : Fin P.nV) (L : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) :
    {L'' : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v) | IsEdge p (P.n' v) P.r ⟨L'', L⟩}.Finite := by
  apply ef_edges_finite_gen
  apply Nat.finite_of_card_ne_zero
  rw [(P.setting v).res_card]
  exact pow_ne_zero _ (P.setting v).prime.ne_zero
def ef_E (v : Fin P.nV) (L : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) :
    Finset (Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) :=
  (ef_places_finite P v L).toFinset
theorem ef_yv_eq (v : Fin P.nV) (F : P.Tup → P.Xsp) (L : P.Tup) :
    Level.yv (P := P) v F L =
      ((p : Kf) ^ P.ArV v) • ∑ L'' ∈ ef_E P v (L v), F (Function.update L v L'') := by
  unfold Level.yv
  congr 1
  exact finsum_mem_eq_finite_toFinset_sum _ (ef_places_finite P v (L v))
theorem ef_yv_add (v : Fin P.nV) (F F' : P.Tup → P.Xsp) :
    Level.yv (P := P) v (F + F') = Level.yv (P := P) v F + Level.yv (P := P) v F' := by
  funext L
  rw [Pi.add_apply, ef_yv_eq, ef_yv_eq, ef_yv_eq, ← smul_add, ← Finset.sum_add_distrib]
  rfl
theorem ef_yv_smul (v : Fin P.nV) (c : O) (F : P.Tup → P.Xsp) :
    Level.yv (P := P) v (c • F) = c • Level.yv (P := P) v F := by
  funext L
  rw [Pi.smul_apply, ef_yv_eq, ef_yv_eq, smul_comm c]
  congr 1
  rw [Finset.smul_sum]
  rfl
end PlacesLevel
variable {p : ℕ}
def yEnd (G : GAtP p) (v : Fin G.P.nV) : Module.End G.O G.Fn where
  toFun := G.yv v
  map_add' F F' := by
    funext i
    exact ef_yv_add G.P v (F i) (F' i)
  map_smul' c F := by
    funext i
    exact ef_yv_smul G.P v c (F i)
@[simp] theorem yEnd_apply (G : GAtP p) (v : Fin G.P.nV) (F : G.Fn) : yEnd G v F = G.yv v F := rfl
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.G0
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
def piLattice₂ (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (s : Slot)
    (Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) :
    Submodule G.O (MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf) :=
  match s with
  | Slot.base => Hten G.O (G.P.lam0 v) fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv
  | Slot.ball => ofV (Nsrc p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv Lv)
  | Slot.dual => ofV (predual (Ntgt p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv Lv))
def latSys (G : GAtP p) (t : Fin G.P.nV → ℕ) (σ : Fin G.P.nV → Slot) : Submodule G.O G.Fn :=
  G.funMod (G.P.sys fun v => piLattice₂ G v (t v) (σ v))
def RestLocChain (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) : Prop :=
  ∀ Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), IsLattice (G.P.W v) Lv →
    piLattice₂ G v tv Slot.base Lv ≤ piLattice₂ G v tv Slot.ball Lv ∧
    piLattice₂ G v tv Slot.dual Lv ≤ piLattice₂ G v tv Slot.base Lv ∧
    (∀ z ∈ piLattice₂ G v tv Slot.ball Lv, G.P.w ^ tv • z ∈ piLattice₂ G v tv Slot.base Lv) ∧
    (∀ z ∈ piLattice₂ G v tv Slot.base Lv, G.P.w ^ tv • z ∈ piLattice₂ G v tv Slot.dual Lv)
def RestNat (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) : Prop :=
  ∀ σ, ∀ v ∈ VV, ∀ x ∈ latSys G t (Function.update σ v Slot.ball),
    G.yv v x ∈ latSys G t (Function.update σ v Slot.dual)
def RestJ (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) (Dd : ℕ)
    (κ : Fin G.P.nV → ℝ) : Prop :=
  ∀ B : Finset (Fin G.P.nV), B ⊆ VV → B.Nonempty →
    ∃ C : Finset G.Fn, (↑C : Set G.Fn) ⊆ latSys G t (vertexLabel B) ∧
      (C.card : ℝ) ≤ (∏ v ∈ B, κ v) * (G.dna : ℝ) ∧
      ∀ x ∈ latSys G t (vertexLabel B), (p : G.O) ^ (Dd + 1) • x ∈
        (⨆ v ∈ B, Submodule.span G.O
          (G.yv v '' (latSys G t (Function.update (vertexLabel B) v Slot.ball) : Set G.Fn))) ⊔
          Submodule.span G.O (↑C : Set G.Fn)
def LocalLatticeChain (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) : Prop :=
  ∀ Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), IsLattice (G.P.W v) Lv →
    (∀ z ∈ piLattice₂ G v tv Slot.base Lv, z ∈ Vsp G.Kf (G.P.lam0 v)) ∧
    (∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e → e.src = Lv →
      HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv ≤
        Re p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e) ∧
    piLattice₂ G v tv Slot.dual Lv ≤ piLattice₂ G v tv Slot.base Lv
def RestLocD (G : GAtP p) (v : Fin G.P.nV) : Prop :=
  ∀ Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), IsLattice (G.P.W v) Lv →
    (∀ z ∈ Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv), z ∈ Vsp G.Kf (G.P.lam0 v)) ∧
    (∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e → e.src = Lv →
      HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv ≤
        Re p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e) ∧
    (∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e → e.tgt = Lv →
      Formalism.GradedWeylDivisibility.dualLat G.O G.Kf (HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv) ≤
        Re' p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e) ∧
    predual (Formalism.GradedWeylDivisibility.dualLat G.O G.Kf (HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv)) ≤
      HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
def nt_EqSub (G : GAtP p) (i : G.comp) : Submodule G.O (G.P.Tup → G.P.Xsp) :=
  ⨅ (γ : (G.lev i).Γ) (L : G.P.Tup), LinearMap.ker
    (LinearMap.proj (R := G.O) (φ := fun _ : G.P.Tup => G.P.Xsp) ((G.lev i).smul γ L) -
      (((G.lev i).χ γ : G.O) • (((G.lev i).actX γ).restrictScalars G.O)) ∘ₗ
        LinearMap.proj (R := G.O) (φ := fun _ : G.P.Tup => G.P.Xsp) L)
def RestEquiv (G : GAtP p) (v : Fin G.P.nV) : Prop :=
  ∀ (i : G.comp) (F : G.P.Tup → G.P.Xsp), F ∈ nt_EqSub G i → Level.yv (P := G.P) v F ∈ nt_EqSub G i
section EdgeMap
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
def nt_phi (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ} (g : GL (Fin k) Qq) :
    (Fin k → Qq) →ₗ[W] (Fin k → Qq) :=
  (Matrix.mulVecLin (g : Matrix (Fin k) (Fin k) Qq)).restrictScalars W
theorem nt_phi_inv (g : GL (Fin k) Qq) (x : Fin k → Qq) : nt_phi W g⁻¹ (nt_phi W g x) = x := by
  show Matrix.mulVec ((g⁻¹ : GL (Fin k) Qq) : Matrix (Fin k) (Fin k) Qq)
    (Matrix.mulVec (g : Matrix (Fin k) (Fin k) Qq) x) = x
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
theorem nt_phi_inv' (g : GL (Fin k) Qq) (x : Fin k → Qq) : nt_phi W g (nt_phi W g⁻¹ x) = x := by
  show Matrix.mulVec (g : Matrix (Fin k) (Fin k) Qq)
    (Matrix.mulVec ((g⁻¹ : GL (Fin k) Qq) : Matrix (Fin k) (Fin k) Qq) x) = x
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
def nt_equivLin (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ} (g : GL (Fin k) Qq) :
    (Fin k → Qq) ≃ₗ[W] (Fin k → Qq) :=
  LinearEquiv.ofLinearMap (nt_phi W g) (nt_phi W g⁻¹) (LinearMap.ext fun x => nt_phi_inv' g x)
    (LinearMap.ext fun x => nt_phi_inv g x)
end EdgeMap
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
def la_tw {Qq Kf : Type} [Field Qq] [Field Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) {k : ℕ}
    (g : Matrix (Fin k) (Fin k) Qq) : Matrix (Fin k) (Fin k) Kf :=
  (ι.comp ((σ ^ s : Qq ≃+* Qq) : Qq →+* Qq)).mapMatrix g
variable {p : ℕ}
def H0IndepOfBasis (O Kf : Type) [CommRing O] [Field Kf] [Algebra O Kf] : Prop :=
  ∀ (m : ℕ) (lam : Fin (m + 1) → ℤ) (g h : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf), IsUnit g.det → IsUnit h.det →
    colSpan O g = colSpan O h → nablaLTw O Kf m lam g ≤ nablaLTw O Kf m lam h
def RestLocEdge (G : GAtP p) (v : Fin G.P.nV) : Prop :=
  ∀ Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), IsLattice (G.P.W v) Lv →
    (∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e → e.src = Lv →
      HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv ≤
        Re p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e) ∧
    (∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e → e.tgt = Lv →
      dualLat G.O G.Kf (HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv) ≤
        Re' p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e)
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
def lb_D {K : Type*} [Field K] (k r : ℕ) (c : K) : Matrix (Fin k) (Fin k) K :=
  Matrix.diagonal fun a => if a.val < r then c⁻¹ else 1
variable {p : ℕ}
def RestEdgeLat (G : GAtP p) (v : Fin G.P.nV) : Prop :=
  ∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e →
    ∃ gs : ℕ → Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) G.Kf, (∀ s, IsUnit (gs s).det) ∧
      (∀ s, extO G.O (G.P.ι v) (G.P.σ v) s e.src = colSpan G.O (gs s)) ∧
      (∀ s, LeAt p (G.P.ι v) (G.P.σ v) G.P.w s e =
        colSpan G.O (gs s * lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w))) ∧
      (∀ s, extO G.O (G.P.ι v) (G.P.σ v) s e.tgt =
        colSpan G.O (gs s * lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w) *
          lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w)))
def RestEdgeBasis (G : GAtP p) (v : Fin G.P.nV) : Prop :=
  ∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e →
    ∃ g : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v), IsEdgeBasis p G.P.r e g
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
def RestHfin (G : GAtP p) : Prop :=
  ∀ L, G.P.IsLatTup L → ∃ S : Finset G.P.Xsp, G.P.Htup L ≤ Submodule.span G.O (↑S : Set G.P.Xsp)
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
def RemainingCountingStatement (G : GAtP p) : Prop :=
  G.TrivStab → G.FinClasses →
  ∀ (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) (Dd cStar : ℕ) (κ : Fin G.P.nV → ℝ), VV.Nonempty →
    (∀ v ∈ VV, LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
      G.P.w G.P.r (G.P.lam0 v) (t v) Dd (κ v) cStar) →
    RestWalk G VV t Dd κ
def RestJAll (G : GAtP p) : Prop :=
  G.TrivStab → G.FinClasses →
  ∀ (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) (Dd cStar : ℕ) (κ : Fin G.P.nV → ℝ), VV.Nonempty →
    (∀ v ∈ VV, LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
      G.P.w G.P.r (G.P.lam0 v) (t v) Dd (κ v) cStar) →
    RestJ G VV t Dd κ
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
abbrev Pol (G : GAtP p) (v : Fin G.P.nV) : Type :=
  MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf
abbrev Lat (G : GAtP p) (v : Fin G.P.nV) : Type := Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)
def upd (G : GAtP p) (L : G.P.Tup) (v : Fin G.P.nV) (A : Lat G v) : G.P.Tup :=
  Function.update (β := fun v => Lat G v) L v A
def sysOf (G : GAtP p) (t : Fin G.P.nV → ℕ) (σ : Fin G.P.nV → Slot) : G.P.Tup → Submodule G.O G.P.Xsp :=
  G.P.sys fun v => piLattice₂ G v (t v) (σ v)
def EquivSys (G : GAtP p) (Hv : G.P.Tup → Submodule G.O G.P.Xsp) : Prop :=
  ∀ (i : G.comp) (γ : (G.lev i).Γ) (L : G.P.Tup), G.P.IsLatTup L → ∀ ξ ∈ Hv L,
    ((G.lev i).χ γ : G.O) • (G.lev i).actX γ ξ ∈ Hv ((G.lev i).smul γ L)
def JEquiv (G : GAtP p) : Prop := ∀ t σ, EquivSys G (sysOf G t σ)
def delta (G : GAtP p) (i : G.comp) (L0 : G.P.Tup) (ξ : G.P.Xsp) : G.Fn := by
  classical
  exact fun i' L => if h : ∃ γ : (G.lev i).Γ, L = (G.lev i).smul γ L0 then
    (if i' = i then ((G.lev i).χ h.choose : G.O) • (G.lev i).actX h.choose ξ else 0) else 0
def sc {X : Type} [AddCommGroup X] (G : GAtP p) [Module G.O X] (c : G.O) (M : Submodule G.O X) : Submodule G.O X :=
  M.map (LinearMap.lsmul G.O X c)
def MBof (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) : Submodule G.O G.Fn := latSys G t (vertexLabel B)
def JBof (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) : Submodule G.O G.Fn :=
  ⨆ v ∈ B, Submodule.span G.O (G.yv v '' (latSys G t (Function.update (vertexLabel B) v Slot.ball) : Set G.Fn))
def IsReps (G : GAtP p) (reps : Finset (G.comp × G.P.Tup)) : Prop :=
  (∀ r ∈ reps, G.P.IsLatTup r.2) ∧
  (∀ r ∈ reps, ∀ r' ∈ reps, r.1 = r'.1 → (∃ γ : (G.lev r.1).Γ, r'.2 = (G.lev r.1).smul γ r.2) → r = r') ∧
  (∀ (i : G.comp) (L : G.P.Tup), G.P.IsLatTup L →
    ∃ r ∈ reps, r.1 = i ∧ ∃ γ : (G.lev r.1).Γ, L = (G.lev r.1).smul γ r.2)
def JDelta (G : GAtP p) : Prop :=
  (∀ i L0 ξ η, delta G i L0 (ξ + η) = delta G i L0 ξ + delta G i L0 η) ∧
  (∀ i L0 (c : G.O) ξ, delta G i L0 (c • ξ) = c • delta G i L0 ξ) ∧
  (∀ (Hv : G.P.Tup → Submodule G.O G.P.Xsp), EquivSys G Hv → ∀ i L0, G.P.IsLatTup L0 → ∀ ξ ∈ Hv L0,
    delta G i L0 ξ ∈ G.funMod Hv) ∧
  (∀ i L0 (γ : (G.lev i).Γ) ξ, G.P.IsLatTup L0 →
    delta G i L0 ξ i ((G.lev i).smul γ L0) = ((G.lev i).χ γ : G.O) • (G.lev i).actX γ ξ) ∧
  (∀ i L0 ξ, G.P.IsLatTup L0 → delta G i L0 ξ i L0 = ξ) ∧
  (∀ i L0 ξ i' L, (i' ≠ i ∨ ¬ ∃ γ : (G.lev i).Γ, L = (G.lev i).smul γ L0) → delta G i L0 ξ i' L = 0) ∧
  (∃ reps, IsReps G reps) ∧
  (∀ reps, IsReps G reps → ∀ (Hv : G.P.Tup → Submodule G.O G.P.Xsp) (F : G.Fn), F ∈ G.funMod Hv →
    F = ∑ r ∈ reps, delta G r.1 r.2 (F r.1 r.2))
def JStep1 (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (E : ℕ) : Prop :=
  ∀ v ∈ B, ∀ (i : G.comp) (L : G.P.Tup), G.P.IsLatTup L → ∀ L'' : Lat G v,
    IsEdge p (G.P.n' v) G.P.r ⟨L'', L v⟩ → ∀ ξ : G.P.Xsp,
    ξ ∈ sysOf G t (Function.update (vertexLabel B) v Slot.ball) (upd G L v L'') →
    (∀ L' : Lat G v, IsEdge p (G.P.n' v) G.P.r ⟨L'', L'⟩ → L' ≠ L v →
      ((p : G.Kf) ^ G.P.ArV v) • ξ ∈ sc G ((p : G.O) ^ E) (sysOf G t (vertexLabel B) (upd G L v L'))) →
    delta G i L (((p : G.Kf) ^ G.P.ArV v) • ξ) ∈ JBof G t B ⊔ sc G ((p : G.O) ^ E) (MBof G t B)
def JSmith (G : GAtP p) (v : Fin G.P.nV) (tv Dd cStar : ℕ) (κ : ℝ) : Prop :=
  ∀ Lv : Lat G v, IsLattice (G.P.W v) Lv →
    ∃ (K : ℕ) (src : Fin K → Lat G v) (F : Fin K → Pol G v)
      (b : Fin (dimV G.Kf (G.P.lam0 v)) → Pol G v) (bad : Finset (Fin (dimV G.Kf (G.P.lam0 v)))),
      (∀ k, IsEdge p (G.P.n' v) G.P.r ⟨src k, Lv⟩) ∧
      (∀ k, F k ∈ piLattice₂ G v tv Slot.ball (src k)) ∧
      (∀ k (L' : Lat G v), IsEdge p (G.P.n' v) G.P.r ⟨src k, L'⟩ → L' ≠ Lv →
        ((p : G.Kf) ^ G.P.ArV v) • F k ∈ sc G (G.P.w ^ cStar) (piLattice₂ G v tv Slot.dual L')) ∧
      piLattice₂ G v tv Slot.dual Lv = Submodule.span G.O (Set.range b) ∧
      (bad.card : ℝ) ≤ κ * (dimV G.Kf (G.P.lam0 v) : ℝ) ∧
      ∀ a, a ∉ bad → (p : G.O) ^ Dd • b a ∈
        Submodule.span G.O (Set.range fun k => ((p : G.Kf) ^ G.P.ArV v) • F k)
def JBase (G : GAtP p) (v : Fin G.P.nV) : Prop :=
  ∀ (tv : ℕ) (Lv : Lat G v), IsLattice (G.P.W v) Lv →
    ∃ b : Fin (dimV G.Kf (G.P.lam0 v)) → Pol G v,
      piLattice₂ G v tv Slot.base Lv = Submodule.span G.O (Set.range b)
def JLocal (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd : ℕ) (κ : Fin G.P.nV → ℝ) : Prop :=
  ∀ (i : G.comp) (L : G.P.Tup), G.P.IsLatTup L →
    ∃ C : Finset G.P.Xsp, (↑C : Set G.P.Xsp) ⊆ sysOf G t (vertexLabel B) L ∧
      (C.card : ℝ) ≤ (∏ v ∈ B, κ v) * ((∏ v, dimV G.Kf (G.P.lam0 v) : ℕ) : ℝ) ∧
      ∀ ξ ∈ sysOf G t (vertexLabel B) L, ∃ g c, (p : G.O) ^ Dd • ξ = g + c ∧
        delta G i L g ∈ JBof G t B ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B) ∧
        c ∈ Submodule.span G.O (↑C : Set G.P.Xsp)
def JRank (G : GAtP p) : Prop :=
  ∀ reps, IsReps G reps → reps.card * ∏ v, dimV G.Kf (G.P.lam0 v) ≤ G.dna
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 MvPolynomial
section Act
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
def jd_f (v : Fin P.nV) (s : Fin (P.n' v)) : P.Qq v →+* Kf :=
  (P.ι v).comp ((P.σ v ^ s.val : P.Qq v ≃+* P.Qq v) : P.Qq v →+* P.Qq v)
variable {P} (C : Level P)
end Act
variable {p : ℕ}
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
def jd_Orb (G : GAtP p) (i : G.comp) (L L' : G.P.Tup) : Prop := ∃ γ : (G.lev i).Γ, L' = (G.lev i).smul γ L
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
def je_rho (Kf : Type) [Field Kf] {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (g : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) :
    MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf →ₗ[Kf]
      MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf :=
  (∏ s, (g s).det ^ (-(lamAt lam0 s (Fin.last m)))) • (blockAct Kf (fun s => (g s)⁻¹)).toLinearMap
theorem je_V (Kf : Type) [Field Kf] {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (g : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf)
    (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) (hz : z ∈ Vsp Kf lam0) :
    je_rho Kf lam0 g z ∈ Vsp Kf lam0 := by
  unfold je_rho
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  unfold Vsp at hz ⊢
  refine (blockActTensor Kf Kf (Fin n') (m + 1) (m + 1) (fun s => (g s)⁻¹)).2 _ _ (fun s F hF => ?_) z hz
  split_ifs at hF ⊢ with hs
  · exact dualWeylRowStable Kf _ _ _ _ F hF
  · rw [(Submodule.mem_bot Kf).1 hF, map_zero]
    exact Submodule.zero_mem _
variable {p : ℕ}
def je_g (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) :
    Fin (G.P.n' v) → Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) G.Kf :=
  fun s => G.P.gPos v s (A : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))
def je_loc (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) : Pol G v →ₗ[G.Kf] Pol G v :=
  je_rho G.Kf (G.P.lam0 v) (je_g G v A)
def je_locV (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) :
    Vsp G.Kf (G.P.lam0 v) →ₗ[G.Kf] Vsp G.Kf (G.P.lam0 v) :=
  (je_loc G v A).restrict fun z hz => je_V G.Kf (G.P.lam0 v) (je_g G v A) z hz
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
section Core
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf] [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]
end Core
variable {p : ℕ}
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
open Pointwise
variable {p : ℕ}
theorem jl_delta_zero (G : GAtP p) (hD : JDelta G) (i : G.comp) (L : G.P.Tup) : delta G i L 0 = 0 := by
  have := hD.2.1 i L 0 0
  rw [zero_smul, zero_smul] at this
  exact this
def jl_Q (G : GAtP p) (hD : JDelta G) (i : G.comp) (L : G.P.Tup) (c₀ : G.O) (T : Submodule G.O G.Fn)
    (Cs : Submodule G.O G.P.Xsp) : Submodule G.O G.P.Xsp where
  carrier := {ξ | ∃ g c, c₀ • ξ = g + c ∧ delta G i L g ∈ T ∧ c ∈ Cs}
  add_mem' := by
    rintro x y ⟨g, c, e, hg, hc⟩ ⟨g', c', e', hg', hc'⟩
    refine ⟨g + g', c + c', ?_, ?_, Cs.add_mem hc hc'⟩
    · rw [smul_add, e, e']; abel
    · rw [hD.1]; exact T.add_mem hg hg'
  zero_mem' := ⟨0, 0, by simp, by rw [jl_delta_zero G hD]; exact T.zero_mem, Cs.zero_mem⟩
  smul_mem' := by
    rintro a x ⟨g, c, e, hg, hc⟩
    refine ⟨a • g, a • c, ?_, ?_, Cs.smul_mem a hc⟩
    · rw [smul_comm, e, smul_add]
    · rw [hD.2.1]; exact T.smul_mem a hg
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
abbrev jr_I (G : GAtP p) (v : Fin G.P.nV) (s : Fin (G.P.n' v)) : Type :=
  ↥(ssIdx (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s)))
instance jr_fin (G : GAtP p) (v : Fin G.P.nV) (s : Fin (G.P.n' v)) : Finite (jr_I G v s) :=
  (sSIdxFinite (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))).to_subtype
abbrev jr_S (G : GAtP p) : Type := Σ v : Fin G.P.nV, Fin (G.P.n' v)
abbrev jr_J (G : GAtP p) : Type := ∀ x : jr_S G, jr_I G x.1 x.2
def jr_psi (G : GAtP p) : jr_S G × (Fin (G.P.m + 1) × Fin (G.P.m + 1)) →
    (Σ v : Fin G.P.nV, Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) :=
  fun y => ⟨y.1.1, (y.1.2, y.2)⟩
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
end Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
end Formalism.MainNotions.G.LatticeSystems


