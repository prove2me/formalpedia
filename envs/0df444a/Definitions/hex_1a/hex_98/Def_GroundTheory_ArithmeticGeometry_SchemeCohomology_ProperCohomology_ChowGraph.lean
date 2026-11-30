-- Prove2me | Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:08:20.405281+00:00
-- url     : https://prove2.me/theorems/1a9847ef-56f0-5d30-9681-97894b0d4fac
-- title:
--   Chow Graph
-- statement:
--   Definitions and structural lemmas for Chow Graph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean

import Theorems.hex_c0.hex_81.Thm_P2M_GroundTheory_Arith_SchemeCoh_eqLocusLift___492cd423a1bc
import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext
import Theorems.hex_07.hex_c3.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lift_mpStr
import Theorems.hex_20.hex_c3.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lift_pr
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_7e.hex_b2.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_toSpecBase
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
namespace ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
abbrev W : X.Opens := ⨅ i, U i
def gP : (W U).toScheme ⟶ ProjSpace.MP A k n :=
  ProjSpace.lift k n ((W U).ι ≫ s)
    (fun i => X.homOfLE (iInf_le U i) ≫ c i ≫ (ProjSpace.stdOpen A (n i) 0).ι) (fun i => by
      rw [Category.assoc, Category.assoc, hc i, ← Category.assoc, Scheme.homOfLE_ι])
@[reassoc (attr := simp)]
lemma gP_mpStr : gP s n U c hc ≫ ProjSpace.mpStr A k n = (W U).ι ≫ s :=
  ProjSpace.lift_mpStr _ _ _ _ _
@[reassoc (attr := simp)]
lemma gP_pr (i : Fin (k + 1)) : gP s n U c hc ≫ ProjSpace.pr A k n i =
    X.homOfLE (iInf_le U i) ≫ c i ≫ (ProjSpace.stdOpen A (n i) 0).ι :=
  ProjSpace.lift_pr _ _ _ _ _ i
abbrev G : Scheme.{u} := pullback s (ProjSpace.mpStr A k n)
def g : (W U).toScheme ⟶ G s n :=
  pullback.lift (W U).ι (gP s n U c hc) (gP_mpStr s n U c hc).symm
@[reassoc (attr := simp)]
lemma g_fst : g s n U c hc ≫ pullback.fst _ _ = (W U).ι := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
lemma g_snd : g s n U c hc ≫ pullback.snd _ _ = gP s n U c hc := pullback.lift_snd _ _ _
lemma isIso_morphismRestrict_of_eq_ι {T : Scheme.{u}} (V : T.Opens) (h : V.toScheme ⟶ T)
    (hh : h = V.ι) : IsIso (h ∣_ V) := by
  subst hh
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  refine ⟨⟨x, by simp⟩, ?_⟩
  exact Subtype.ext ((morphismRestrict_base_coe _ _ _).trans rfl)
variable [IsProper (ProjSpace.mpStr A k n)]
instance isClosedImmersion_g_restrict :
    IsClosedImmersion (g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ W U)) := by
  have h1 : IsIso ((g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ W U)) ≫
      (pullback.fst s (ProjSpace.mpStr A k n) ∣_ W U)) := by
    rw [← morphismRestrict_comp]
    exact isIso_morphismRestrict_of_eq_ι _ _ (g_fst s n U c hc)
  exact IsClosedImmersion.of_comp _ (pullback.fst s (ProjSpace.mpStr A k n) ∣_ W U)
variable [QuasiCompact (g s n U c hc)]
abbrev X' : Scheme.{u} := (g s n U c hc).image
abbrev ι' : X' s n U c hc ⟶ G s n := (g s n U c hc).imageι
abbrev π : X' s n U c hc ⟶ X := ι' s n U c hc ≫ pullback.fst _ _
abbrev q : X' s n U c hc ⟶ ProjSpace.MP A k n := ι' s n U c hc ≫ pullback.snd _ _
abbrev V (i : Fin (k + 1)) : (ProjSpace.MP A k n).Opens :=
  ProjSpace.pr A k n i ⁻¹ᵁ ProjSpace.stdOpen A (n i) 0
abbrev αU (i : Fin (k + 1)) : (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i).toScheme ⟶
    projectiveSpace A (n i) :=
  (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i).ι ≫ pullback.snd _ _ ≫ ProjSpace.pr A k n i
abbrev βU (i : Fin (k + 1)) : (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i).toScheme ⟶
    projectiveSpace A (n i) :=
  (pullback.fst s (ProjSpace.mpStr A k n) ∣_ U i) ≫ c i ≫ (ProjSpace.stdOpen A (n i) 0).ι
section OverV
variable (i : Fin (k + 1))
abbrev ρ : (V (A := A) n i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme :=
  ProjSpace.pr A k n i ∣_ ProjSpace.stdOpen A (n i) 0
abbrev F : Scheme.{u} := pullback (c i) (ρ (A := A) n i)
abbrev O : (G s n).Opens := pullback.snd s (ProjSpace.mpStr A k n) ⁻¹ᵁ V (A := A) n i
abbrev τ : (O s n i).toScheme ⟶ (V (A := A) n i).toScheme := pullback.snd s (ProjSpace.mpStr A k n) ∣_ V (A := A) n i
abbrev E : Scheme.{u} := pullback (pullback.snd (c i) (ρ (A := A) n i)) (τ s n i)
abbrev eX : E s n U c i ⟶ X := pullback.fst _ _ ≫ pullback.fst _ _ ≫ (U i).ι
abbrev eX' : E s n U c i ⟶ X := pullback.snd _ _ ≫ (O s n i).ι ≫ pullback.fst _ _
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] in
include hc in
lemma eX_eX'_over : eX s n U c i ≫ s = eX' s n U c i ≫ s := by
  have h1 : pullback.fst (c i) (ρ (A := A) n i) ≫ c i ≫ (ProjSpace.stdOpen A (n i) 0).ι =
      pullback.snd (c i) (ρ (A := A) n i) ≫ (V (A := A) n i).ι ≫ ProjSpace.pr A k n i := by
    rw [← morphismRestrict_ι, ← Category.assoc, pullback.condition, Category.assoc]
  have h2 := congrArg (· ≫ ProjSpace.toSpecBase A (n i)) h1
  simp only [Category.assoc, hc i, ProjSpace.pr_toSpecBase] at h2
  simp only [eX, eX', Category.assoc, h2, pullback.condition]
  rw [pullback.condition_assoc, morphismRestrict_ι_assoc]
variable [IsSeparated s]
abbrev Q : Scheme.{u} := eqLocus s (eX s n U c i) (eX' s n U c i) (eX_eX'_over s n U c hc i)
abbrev Qo : Q s n U c hc i ⟶ (O s n i).toScheme := eqLocusι _ _ _ _ ≫ pullback.snd _ _
abbrev Qφ : Q s n U c hc i ⟶ F n U c i := eqLocusι _ _ _ _ ≫ pullback.fst _ _
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] [IsSeparated s] in
include hc in

lemma F_over : pullback.fst (c i) (ρ (A := A) n i) ≫ (U i).ι ≫ s =
    pullback.snd (c i) (ρ (A := A) n i) ≫ (V (A := A) n i).ι ≫ ProjSpace.mpStr A k n := by
  have h1 : pullback.fst (c i) (ρ (A := A) n i) ≫ c i ≫ (ProjSpace.stdOpen A (n i) 0).ι =
      pullback.snd (c i) (ρ (A := A) n i) ≫ (V (A := A) n i).ι ≫ ProjSpace.pr A k n i := by
    rw [← morphismRestrict_ι, ← Category.assoc, pullback.condition, Category.assoc]
  have h2 := congrArg (· ≫ ProjSpace.toSpecBase A (n i)) h1
  simpa only [Category.assoc, hc i, ProjSpace.pr_toSpecBase] using h2
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] [IsSeparated s] in

def gF : (g s n U c hc ⁻¹ᵁ O s n i).toScheme ⟶ F n U c i :=
  pullback.lift ((g s n U c hc ⁻¹ᵁ O s n i).ι ≫ X.homOfLE (iInf_le U i))
    ((g s n U c hc ∣_ O s n i) ≫ τ s n i) (by
      rw [← cancel_mono (ProjSpace.stdOpen A (n i) 0).ι]
      simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, g_snd_assoc, gP_pr])
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] [IsSeparated s] in

def gE : (g s n U c hc ⁻¹ᵁ O s n i).toScheme ⟶ E s n U c i :=
  pullback.lift (gF s n U c hc i) (g s n U c hc ∣_ O s n i) (pullback.lift_snd _ _ _)
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] in

def gQ : (g s n U c hc ⁻¹ᵁ O s n i).toScheme ⟶ Q s n U c hc i :=
  eqLocusLift _ _ _ _ (gE s n U c hc i) (by
    simp only [gE, gF, eX, eX', pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι_assoc, g_fst])
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] [IsSeparated s] in
@[reassoc]
lemma gQ_Qo : gQ s n U c hc i ≫ Qo s n U c hc i = g s n U c hc ∣_ O s n i := by
  simp only [gQ, Qo, (reassoc_of% @P2M_GroundTheory_Arith_SchemeCoh_eqLocusLift___492cd423a1bc), gE]
  exact pullback.lift_snd _ _ _
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] in

def σG : F n U c i ⟶ G s n :=
  pullback.lift (pullback.fst _ _ ≫ (U i).ι) (pullback.snd _ _ ≫ (V (A := A) n i).ι)
    (by simpa only [Category.assoc] using F_over s n U c hc i)
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] [IsSeparated s] in
lemma range_σG : Set.range (σG s n U c hc i).base ⊆ Set.range (O s n i).ι.base := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  change (pullback.snd s (ProjSpace.mpStr A k n)).base ((σG s n U c hc i).base x) ∈ V (A := A) n i
  have : σG s n U c hc i ≫ pullback.snd s (ProjSpace.mpStr A k n) =
      pullback.snd _ _ ≫ (V (A := A) n i).ι := pullback.lift_snd _ _ _
  have h2 : x ∈ (σG s n U c hc i ≫ pullback.snd s (ProjSpace.mpStr A k n)) ⁻¹ᵁ V (A := A) n i := by
    rw [this]
    exact Subtype.prop ((pullback.snd (c i) (ρ (A := A) n i)).base x)
  exact h2
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] in

def σO : F n U c i ⟶ (O s n i).toScheme :=
  IsOpenImmersion.lift (O s n i).ι (σG s n U c hc i) (range_σG s n U c hc i)
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] [IsSeparated s] in
@[reassoc (attr := simp)]
lemma σO_ι : σO s n U c hc i ≫ (O s n i).ι = σG s n U c hc i := IsOpenImmersion.lift_fac _ _ _
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] in

def σE : F n U c i ⟶ E s n U c i :=
  pullback.lift (𝟙 _) (σO s n U c hc i) (by
    rw [← cancel_mono (V (A := A) n i).ι]
    simp only [Category.assoc, Category.id_comp, τ, morphismRestrict_ι, σO_ι_assoc, σG]
    exact (pullback.lift_snd _ _ _).symm)
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] in

def σ : F n U c i ⟶ Q s n U c hc i :=
  eqLocusLift _ _ _ _ (σE s n U c hc i) (by
    simp only [σE, eX, eX', pullback.lift_fst_assoc, pullback.lift_snd_assoc, σO_ι_assoc, σG,
      Category.id_comp, pullback.lift_fst])
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)] in

instance isIso_Qφ [IsClosedImmersion (c i)] : IsIso (Qφ s n U c hc i) := by
  refine ⟨⟨σ s n U c hc i, ?_, ?_⟩⟩
  · have hmono : Mono (Qo s n U c hc i) := by unfold Qo; infer_instance
    rw [← cancel_mono (Qo s n U c hc i), Category.id_comp]
    rw [← cancel_mono (O s n i).ι]
    apply pullback.hom_ext
    · simp only [Qφ, Qo, σ, Category.assoc, (reassoc_of% @P2M_GroundTheory_Arith_SchemeCoh_eqLocusLift___492cd423a1bc), σE, pullback.lift_snd_assoc,
        σO_ι_assoc, σG, pullback.lift_fst]
      exact eqLocusι_comp_eq _ _ _ _
    · simp only [Qφ, Qo, σ, Category.assoc, (reassoc_of% @P2M_GroundTheory_Arith_SchemeCoh_eqLocusLift___492cd423a1bc), σE, σO_ι_assoc, σG,
        pullback.lift_snd]
      rw [← morphismRestrict_ι, pullback.condition_assoc]
  · simp only [Qφ, σ, (reassoc_of% @P2M_GroundTheory_Arith_SchemeCoh_eqLocusLift___492cd423a1bc), σE, pullback.lift_fst]
end OverV
end ChowGraph
end
end GroundTheory.Arith.SchemeCoh


