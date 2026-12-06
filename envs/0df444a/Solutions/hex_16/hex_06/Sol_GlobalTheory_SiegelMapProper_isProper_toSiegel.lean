-- Prove2me | solution 1 for GlobalTheory.SiegelMapProper.isProper_toSiegel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:19:50.314479+00:00
-- url     : https://prove2.me/submissions/7bb23d28-6d50-4f26-a3de-35bf6737cdf6

import Mathlib
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELOfTmap
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChangeStatement
import Definitions.hex_4e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumModuliFamilyStatement
import Definitions.hex_a8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuativeLiftGenericPointStatement
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_01.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelExt
import Theorems.hex_16.hex_78.Thm_GlobalTheory_SiegelMapProper_injective_of_generic
import Theorems.hex_bd.hex_8a.Thm_GlobalTheory_SiegelMapProper_isQProjOver_of_isPullback
import Theorems.hex_bf.hex_ed.Thm_GlobalTheory_SiegelMapProper_spMap_comp_spMap
import Theorems.hex_7b.hex_20.Thm_GlobalTheory_SiegelPullComp_id_comp_cancel
import Theorems.hex_e7.hex_8d.Thm_GlobalTheory_T_siegelPre_pullback_principal_ringChange
import Theorems.hex_79.hex_9c.Thm_GlobalTheory_T_siegel_structure_pullback
import Theorems.hex_37.hex_86.Thm_GlobalTheory_T_symplectic_datum_moduli_family
import Theorems.hex_1d.hex_be.Thm_GlobalTheory_T_thetaLevelPullback_id_comp_cancel
import Theorems.hex_38.hex_4e.Thm_GlobalTheory_T_valuative_lift_generic_point
import Theorems.hex_41.hex_d2.Thm_GlobalTheory_exists_isPEL_of_tmap
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_tObj_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegelMapProper
theorem solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (ρ : o), Odd k → 3 ≤ k → (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → em (b.ζ : o) = zeta k → ArBase em → ∀ (X : Scheme.{0}) (s : X ⟶ Sp o) (t : TObj g k J b s) (τ : SAB H X), PELRep D a bas ρ t → IsPEL D a bas ρ t τ → ∀ (p : ℕ) (Ag : SiegelFamily g p k), p.Prime → k.Coprime p → SRep Ag → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (O : Type) [CommRing O] (i : O →+* ℂ) (z : ZP p k →+* O) (bb : o →+* O), Function.Injective i → GlobalTheory.Models.IsInc (ZP p k).subtype i z → GlobalTheory.Models.IsInc em i bb → IsNoetherianRing O → ∀ (T : Scheme.{0}) (sT : T ⟶ Sp O) (f : T ⟶ X), IsPullback f sT s (spMap bb) → ∀ (tT : TObj g k J b (sT ≫ spMap bb)) (c : SiegPre g k (zetaZP p k) (sT ≫ spMap z)) (u : T ⟶ pullback Ag.s (spMap z)), TMap tT t f → TSieg bas bas' tT c → u ≫ pullback.snd _ _ = sT → SiegPB c Ag.univ (u ≫ pullback.fst _ _) → IsProper u := by
  intro L1 L2 L3 E _ _ _ H D g J _ a w w' bas hpq hbas hw hw' hcl k o _ b em ρ _ _ hk hρ _ har X s t τ hrep hpel
    p Ag _ _ hS bas' hbas' O _ i z bb hi _ hbb hO T sT f hT tT c u htT hc hu hcu
  have : IsDomain O := hi.isDomain i
  have : CharZero O := i.charZero
  have hbbi : Function.Injective bb := fun x y e => har.2.2 (by rw [← hbb x, ← hbb y, e])
  have := hrep.flat
  have : Flat sT := MorphismProperty.of_isPullback (P := @Flat) hT inferInstance
  have := hS.1
  have := Ag.smooth
  have : Smooth Ag.s := SmoothOfRelativeDimension.smooth (g * (g + 1) / 2) Ag.s
  refine GlobalTheory.T.valuative_lift_generic_point O T _ u (pullback.snd Ag.s (spMap z)) (hu ▸ isQProjOver_of_isPullback hT hrep.qproj)
    inferInstance inferInstance ?_
  intro V K _ _ _ _ _ _ x y hx hxy
  obtain ⟨δ', hδ⟩ := Spec.map_surjective (y ≫ pullback.snd Ag.s (spMap z))
  obtain ⟨δ, rfl⟩ : ∃ δ : O →+* V, CommRingCat.ofHom δ = δ' := ⟨δ'.hom, rfl⟩
  change spMap δ = _ at hδ
  have hxs : x ≫ sT = spMap (algebraMap V K) ≫ spMap δ := by
    rw [← hu, ← Category.assoc, hxy, Category.assoc, hδ]
  have hinj : Function.Injective ((algebraMap V K).comp δ) :=
    injective_of_generic sT x hx _ (by rw [hxs, _root_.GlobalTheory.SiegelMapProper.spMap_comp_spMap])
  have : CharZero K := charZero_of_injective_ringHom hinj
  have hδi : Function.Injective δ := Function.Injective.of_comp (f := algebraMap V K) hinj
  have hxf : (x ≫ f) ≫ s = spMap (algebraMap V K) ≫ spMap (δ.comp bb) := by
    rw [Category.assoc, hT.w, ← Category.assoc, hxs, Category.assoc, _root_.GlobalTheory.SiegelMapProper.spMap_comp_spMap]
  have hid : spMap (RingHom.id (ZP p k)) = 𝟙 _ := Spec.map_id _

  have hV := GlobalTheory.T.siegelPre_pullback_principal_ringChange g k _ _ (zetaZP p k) (zetaZP p k) (RingHom.id _) _ _ Ag.s
    ((y ≫ pullback.fst _ _) ≫ Ag.s) (y ≫ pullback.fst Ag.s (spMap z)) rfl (by rw [hid, Category.comp_id])
  obtain ⟨cV, hcV⟩ := hV.1 Ag.univ
  have hpr : cV.Principal := hV.2.1 _ _ hcV Ag.princ

  obtain ⟨cK, hcK⟩ := (GlobalTheory.T.siegelPre_pullback_principal_ringChange g k _ _ (zetaZP p k) (zetaZP p k) (RingHom.id _) _ _ (sT ≫ spMap z)
    (x ≫ sT ≫ spMap z) x rfl (by rw [hid, Category.comp_id])).1 c
  obtain ⟨tK, htK⟩ := GlobalTheory.tObj_pull o g k J b _ _ (sT ≫ spMap bb) ((x ≫ f) ≫ s) x tT
    (by rw [Category.assoc, hT.w])
  have htKf : TMap tK t (x ≫ f) := ((GlobalTheory.T.thetaLevelPullback_id_comp_cancel o g k J b _ _ _ _ _ _ t tT tK).2 f x htT).1 htK
  obtain ⟨τK, hτK⟩ := GlobalTheory.exists_isPEL_of_tmap E H D g J a bas k o b ρ _ _ _ _ t tK τ (x ≫ f) rfl htKf hpel
  have hsK : TSieg bas bas' tK cK :=
    (GlobalTheory.T.siegel_structure_pullback g k J _ bas bas' o _ b _ _ _ _ _ _ _ tT c tK cK x hc htK).1 hcK
  have hcKV : SiegPB cK cV (spMap (algebraMap V K)) := by
    refine ((GlobalTheory.SiegelPullComp.id_comp_cancel g k _ _ _ _ _ _ _ _ _ _ _ _ Ag.univ cV cK _ _).2 hcV).2 ?_
    rw [← Category.assoc (spMap (algebraMap V K)), ← hxy, Category.assoc x u]
    exact ((GlobalTheory.SiegelPullComp.id_comp_cancel g k _ _ _ _ _ _ _ _ _ _ _ _ Ag.univ c cK _ _).2 hcu).1 hcK
  obtain ⟨tV, τV, hτV, htV⟩ := GlobalTheory.T.symplectic_datum_moduli_family L1 L2 L3 E H D g J a w w' bas hpq hbas hw hw' hcl bas' hbas' k o _ b em ρ _
    V K (δ.comp bb) _ _ _ cV cK tK τK hk hρ har hxf hpr hcKV hsK hτK
  obtain ⟨fV, hfV, hmV⟩ := hrep.rep V (δ.comp bb) tV τV (hδi.comp hbbi) hτV
  have he : spMap (algebraMap V K) ≫ fV = x ≫ f :=
    hrep.inj K _ _ _ tK (by rw [hxf, Category.assoc, hfV])
      (((GlobalTheory.T.thetaLevelPullback_id_comp_cancel o g k J b _ _ _ _ _ _ t tV tK).2 fV _ hmV).1 htV) htKf
  refine ⟨hT.lift fV (spMap δ) (by rw [hfV, _root_.GlobalTheory.SiegelMapProper.spMap_comp_spMap]), hT.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hT.lift_fst, he]
  · rw [Category.assoc, hT.lift_snd, hxs]
