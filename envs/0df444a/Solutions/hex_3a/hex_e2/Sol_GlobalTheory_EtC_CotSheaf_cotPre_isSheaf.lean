-- Prove2me | solution 1 for GlobalTheory.EtC.CotSheaf.cotPre_isSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:51.988859+00:00
-- url     : https://prove2.me/submissions/ebfc7b85-7d72-4412-b24c-1788d3885a48

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
import Theorems.hex_02.hex_33.Thm_GlobalTheory_EtC_CotSheaf_res_res
import Theorems.hex_30.hex_10.Thm_GlobalTheory_EtC_CotSheaf_res_id
import Theorems.hex_c4.hex_50.Thm_GlobalTheory_EtC_CotSheaf_prod_ext
import Theorems.hex_d9.hex_92.Thm_GlobalTheory_EtC_CotSheaf_simplexImage_fst_schemeProductSimplexIdFirst
import Theorems.hex_0a.hex_c1.Thm_GlobalTheory_EtC_CotSheaf_simplexImage_snd_schemeProductSimplexIdFirst
import Theorems.hex_40.hex_06.Thm_GlobalTheory_EtC_CotSheaf_fst_pm
import Theorems.hex_f5.hex_a6.Thm_GlobalTheory_EtC_CotSheaf_snd_pm
import Theorems.hex_6c.hex_d8.Thm_GlobalTheory_EtC_CotSheaf_fst_res
import Theorems.hex_8d.hex_ee.Thm_GlobalTheory_EtC_CotSheaf_snd_res
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_EtC_CotSheaf_yres_eq
import Theorems.hex_55.hex_eb.Thm_GlobalTheory_EtC_CupSpec_ev_exists
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_EtC_CupSpec_ev_pull
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
variable {p : ℕ}
namespace GlobalTheory.EtC.CotSheaf
theorem _root_.solution (R : Type) [CommRing R] (q N : ℕ) (I : Cx R) (n : ℤ) :
    Presheaf.IsSheaf Scheme.etaleTopology.{0} (cotPre R q N I n) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{1} (ULift.{1} R))), isSheaf_iff_isSheaf_of_type]
  have hQ : ∀ s, Presieve.IsSheaf Scheme.etaleTopology.{0} ((I.X s).obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) :=
    fun s => (isSheaf_iff_isSheaf_of_type _ _).1 ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _)).1 (I.X s).cond)
  have sres_res : ∀ (s : ℤ) {V W W' : Scheme.{0}} (k : W ⟶ V) (g : W' ⟶ W) (v : Sec (I.X s) V),
      Sec.res g (Sec.res k v) = Sec.res (g ≫ k) v := fun s V W W' k g v =>
    (ConcreteCategory.congr_hom (((I.X s).obj).map_comp k.op g.op) v).symm
  have sres_id : ∀ (s : ℤ) {V : Scheme.{0}} (v : Sec (I.X s) V), Sec.res (𝟙 V) v = v := fun s V v =>
    ConcreteCategory.congr_hom (((I.X s).obj).map_id (op V)) v
  intro U S hS
  have hsep : Presieve.IsSeparatedFor (cotPre R q N I n ⋙ forget _) S.arrows := by
    intro x α β hα hβ
    have hc : ∀ (W : Scheme.{0}) (c : W ⟶ U), S.arrows c →
        (Cochain.ofHom ((chains R).map (prod.map (sch.map c) (𝟙 (fibQ q N))))).comp α (zero_add n) =
        (Cochain.ofHom ((chains R).map (prod.map (sch.map c) (𝟙 (fibQ q N))))).comp β (zero_add n) :=
      fun W c hc => (hα c hc).trans (hβ c hc).symm
    refine ev_ext _ _ fun p s h V y => ?_
    refine (hQ s _ (Scheme.etaleTopology.pullback_stable (Sx.map prod.fst y : V ⟶ U) hS)).isSeparatedFor.ext
      fun W k hk => ?_
    have e1 := ev_res (R := R) (E := sch.obj U ⨯ fibQ q N) (I := I) (n := n) α p s h k y
    have e2 := ev_res (R := R) (E := sch.obj U ⨯ fibQ q N) (I := I) (n := n) β p s h k y
    refine e1.trans (Eq.trans ?_ e2.symm)
    have e3 := ev_pull (R := R) (I := I) (n := n) (prod.map (sch.map (k ≫ (Sx.map prod.fst y : V ⟶ U))) (𝟙 (fibQ q N))) α
      p s h W (mk1 ((Sx.map prod.snd y).res k))
    have e4 := ev_pull (R := R) (I := I) (n := n) (prod.map (sch.map (k ≫ (Sx.map prod.fst y : V ⟶ U))) (𝟙 (fibQ q N))) β
      p s h W (mk1 ((Sx.map prod.snd y).res k))
    rw [yres_eq k y, ← e3, ← e4, hc _ _ hk]
  refine hsep.isSheafFor fun x hx => ?_
  have hx' := (Presieve.compatible_iff_sieveCompatible x).1 hx
  have evx : ∀ (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) {V W : Scheme.{0}} (c c' : W ⟶ U) (hc : S.arrows c)
      (hc' : S.arrows c') (w w' : Sx (sch.obj W ⨯ fibQ q N) p V), c = c' → w = w' →
        ev (x c hc) p s h V w = ev (x c' hc') p s h V w' := by
    rintro p s h V W c c' hc hc' w w' rfl rfl
    rfl
  have gen : ∀ (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) {V W : Scheme.{0}} (c : W ⟶ U) (hc : S.arrows c)
      (w : Sx (sch.obj W ⨯ fibQ q N) p V), ev (x c hc) p s h V w =
        ev (x ((Sx.map prod.fst w : V ⟶ W) ≫ c) (S.downward_closed hc _)) p s h V (mk1 (Sx.map prod.snd w)) := by
    intro p s h V W c hc w
    have e2 := ev_pull (R := R) (I := I) (n := n) (E := sch.obj W ⨯ fibQ q N)
      (prod.map (sch.map (Sx.map prod.fst w : V ⟶ W)) (𝟙 (fibQ q N))) (x c hc) p s h V (mk1 (Sx.map prod.snd w))
    rw [hx' c (Sx.map prod.fst w : V ⟶ W) hc]
    refine Eq.trans ?_ e2.symm
    congr 1
    exact (prod_ext ((fst_pm (Sx.map prod.fst w : V ⟶ W) (mk1 (Sx.map prod.snd w))).trans (by rw [simplexImage_fst_schemeProductSimplexIdFirst]; exact Category.id_comp _))
      ((snd_pm (Sx.map prod.fst w : V ⟶ W) (mk1 (Sx.map prod.snd w))).trans (simplexImage_snd_schemeProductSimplexIdFirst _))).symm
  let φ : ∀ (p : ℕ) (s : ℤ) (_ : -(p : ℤ) + n = s) (V : Scheme.{0}) (y : Sx (sch.obj U ⨯ fibQ q N) p V),
      Presieve.FamilyOfElements ((I.X s).obj ⋙ forget (ModuleCat.{1} (ULift.{1} R)))
        (S.pullback (Sx.map prod.fst y : V ⟶ U)).arrows :=
    fun p s h V y W k hk => ev (x (k ≫ Sx.map prod.fst y) hk) p s h W (mk1 ((Sx.map prod.snd y).res k))
  have hφ : ∀ p s h V y, (φ p s h V y).Compatible := by
    intro p s h V y
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W W' k g hk
    change ev (x (g ≫ k ≫ _) _) p s h W' (mk1 _) = Sec.res g (ev (x (k ≫ _) hk) p s h W (mk1 _))
    refine Eq.trans ?_ (ev_res (R := R) (E := sch.obj W ⨯ fibQ q N) (I := I) (n := n) (x (k ≫ _) hk) p s h g _).symm
    refine Eq.trans ?_ (gen p s h _ hk _).symm
    apply evx
    · rw [fst_res, simplexImage_fst_schemeProductSimplexIdFirst, Category.comp_id]
    · rw [snd_res, simplexImage_snd_schemeProductSimplexIdFirst, res_res]
  let val : ∀ (p : ℕ) (s : ℤ) (_ : -(p : ℤ) + n = s) (V : Scheme.{0}), Sx (sch.obj U ⨯ fibQ q N) p V → Sec (I.X s) V :=
    fun p s h V y => (hQ s _ (Scheme.etaleTopology.pullback_stable (Sx.map prod.fst y : V ⟶ U) hS)).amalgamate
      (φ p s h V y) (hφ p s h V y)
  have hval : ∀ p s h V y {W : Scheme.{0}} (k : W ⟶ V) (hk : S.arrows (k ≫ Sx.map prod.fst y)),
      Sec.res k (val p s h V y) = ev (x (k ≫ Sx.map prod.fst y) hk) p s h W (mk1 ((Sx.map prod.snd y).res k)) :=
    fun p s h V y W k hk =>
      (hQ s _ (Scheme.etaleTopology.pullback_stable (Sx.map prod.fst y : V ⟶ U) hS)).valid_glue (hφ p s h V y) k hk
  have hnat : ∀ p s h (V V' : Scheme.{0}) (g : V' ⟶ V) (y : Sx (sch.obj U ⨯ fibQ q N) p V),
      Sec.res g (val p s h V y) = val p s h V' (y.res g) := by
    intro p s h V V' g y
    refine (hQ s _ (Scheme.etaleTopology.pullback_stable (Sx.map prod.fst (y.res g) : V' ⟶ U) hS)).isSeparatedFor.ext
      fun W k hk => ?_
    change Sec.res k (Sec.res g _) = Sec.res k (val p s h V' (y.res g))
    have hk' : S.arrows ((k ≫ g) ≫ Sx.map prod.fst y) := by
      have : S.arrows (k ≫ Sx.map prod.fst (y.res g)) := hk
      rw [fst_res] at this
      convert this using 2
      exact Category.assoc _ _ _
    rw [sres_res, hval _ _ _ _ _ _ hk', hval _ _ _ _ _ _ hk]
    apply evx
    · rw [fst_res]
      exact Category.assoc _ _ _
    · rw [snd_res, res_res]
  obtain ⟨α, hα⟩ := ev_exists (E := sch.obj U ⨯ fibQ q N) (I := I) (n := n) val
    (fun p s h V' V g y => hnat p s h V V' g y)
  refine ⟨α, fun W c hc => ?_⟩
  change (Cochain.ofHom ((chains R).map (prod.map (sch.map c) (𝟙 (fibQ q N))))).comp α (zero_add n) = x c hc
  refine ev_ext _ _ fun p s h V w => ?_
  have h1 : S.arrows (𝟙 V ≫ Sx.map prod.fst (Sx.map (prod.map (sch.map c) (𝟙 (fibQ q N))) w)) := by
    have := S.downward_closed hc (Sx.map prod.fst w : V ⟶ W)
    convert this using 2
    exact (Category.id_comp _).trans (fst_pm c w)
  refine (ev_pull (R := R) (I := I) (n := n) (E := sch.obj U ⨯ fibQ q N) _ α p s h V w).trans ?_
  rw [hα]
  refine (sres_id s _).symm.trans ((hval _ _ _ _ _ _ h1).trans ?_)
  refine Eq.trans ?_ (gen p s h c hc w).symm
  apply evx
  · exact (Category.id_comp _).trans (fst_pm c w)
  · rw [res_id, snd_pm]
end GlobalTheory.EtC.CotSheaf
