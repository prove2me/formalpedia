-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.ri_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:13.696484+00:00
-- url     : https://prove2.me/submissions/6e53952d-5b39-4b61-a559-bd3aab45f5fd

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf
import Theorems.hex_08.hex_2c.Thm_CrystallineSemistableComparison_Onto_cx_cls_eq_zero
import Theorems.hex_7c.hex_ac.Thm_CrystallineSemistableComparison_Onto_rc_d_val
import Theorems.hex_cf.hex_55.Thm_CrystallineSemistableComparison_Onto_morU_resU
import Theorems.hex_fc.hex_4e.Thm_CrystallineSemistableComparison_Onto_morU_restrict
import Theorems.hex_d4.hex_c5.Thm_CrystallineSemistableComparison_Onto_resU_restrict
import Theorems.hex_e0.hex_16.Thm_CrystallineSemistableComparison_Onto_restrict_relS
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (hSL : SiteLaws) (hMV : MVBij) (hCD : CovDesc) (hZR : ZarRel) (hTop : TopRes)
    {K : Type} [Field K] {W Z Y : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z) [Mono i] (π : Y ⟶ Z)
    (ι : Type) [DecidableEq ι] (f : ι → Z.Opens) (hf : (⨆ o, f o) = ⊤)
    (hQ : Cosieve (On q i)) (hQ' : Cosieve (On (π ≫ q) (pullback.snd i π)))
    (hloc : ∀ (S : Finset ι), S.Nonempty → ∀ (a : ℕ) h h' (n : ℕ),
      Function.Bijective ((pullRC π rfl a (U := capU (fun o => inU q (f o)) S)
        (U' := capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ f o)) S) hQ hQ' h h').mapH n))
    (a n : ℕ) (z : CH.Cn (G q a) n) (hz : CH.d (G q a) n z = 0) (hrel : z ∈ relS (G q a) (On q i) n)
    (hnull : RelNull (G (π ≫ q) a) (On (π ≫ q) (pullback.snd i π)) n (pullC π rfl a n z)) :
    RelNull (G q a) (On q i) n z := by
  obtain ⟨hcosZ, -, htopZ, -, hpre, hon⟩ := hSL K W Z Y q i π
  have hcosY := (hSL K Y Y Y (π ≫ q) (𝟙 Y) (𝟙 Y)).1
  let UA : ι → ObjectProperty (Thick (smFun Z q)) := fun o => inU q (f o)
  let UB : ι → ObjectProperty (Thick (smFun Y (π ≫ q))) := fun o => inU (π ≫ q) (π ⁻¹ᵁ f o)
  let A := covSy (G q a) UA hQ
  let B := covSy (G (π ≫ q) a) UB hQ'
  have hcap : ∀ S : Finset ι, ∀ T, capU UB S T → capU UA S ((smS π rfl).G.obj T) := fun S T hT =>
    ⟨let ⟨α, h⟩ := hT.1; ⟨α, ((hpre (f α) T).1 h)⟩, fun α hα => (hpre (f α) T).1 (hT.2 α hα)⟩
  have hOn : ∀ T, On (π ≫ q) (pullback.snd i π) T → On q i ((smS π rfl).G.obj T) := fun T h => (hon T).1 h
  let m : A.Hom B :=
    { φ := fun S => pullRC π rfl a (U := capU UA S) (U' := capU UB S) hQ hQ' (hcap S) hOn
      nat := fun h n x => Subtype.ext (morU_resU (morG π rfl a) _ _ (hcap _) (hcap _) n x.1) }
  have hA : A.Desc := hCD K ι _ (G q a) UA (On q i) hQ fun o => hcosZ _
  have hB : B.Desc := hCD K ι _ (G (π ≫ q) a) UB (On (π ≫ q) (pullback.snd i π)) hQ' fun o => hcosY _
  have hinj : Function.Injective ((m.φ ∅).mapH n) :=
    (hMV K ι A B m hA hB (fun S hS k => hloc S hS a (hcap S) hOn k) n).1

  have hmemE := restrict_relS (G q a) (capU UA ∅) (On q i) n z hrel
  let xE : (A.K ∅).X n := ⟨_, hmemE⟩
  have hxE : (A.K ∅).d n xE = 0 := Subtype.ext ((rc_d_val (G q a) (capU UA ∅) hQ n xE).trans (by
    rw [CH.Mor.d_pullC, hz, map_zero]; rfl))
  have hφE : ((m.φ ∅).f n xE).1 = (CH.Mor.restrict (G (π ≫ q) a) (capU UB ∅).ι).pullC n (pullC π rfl a n z) :=
    morU_restrict (morG π rfl a) (hcap ∅) n z
  have hclsE : (A.K ∅).cls xE hxE = 0 := by
    apply hinj
    rw [map_zero]
    change (B.K ∅).cls ((m.φ ∅).f n xE) _ = 0
    rw [cx_cls_eq_zero]
    cases n with
    | zero =>
      have h0 : pullC π rfl a 0 z = 0 := hnull
      apply Subtype.ext
      rw [hφE, h0, map_zero]
      rfl
    | succ n =>
      obtain ⟨b, hb, hdb⟩ := hnull
      refine ⟨⟨(CH.Mor.restrict (G (π ≫ q) a) (capU UB ∅).ι).pullC n b, fun s hs => hb _ hs⟩, Subtype.ext ?_⟩
      rw [hφE, ← hdb]
      exact (rc_d_val (G (π ≫ q) a) (capU UB ∅) hQ' n _).trans (CH.Mor.d_pullC _ n b)

  have hZar : ∀ (P : ObjectProperty (Thick (smFun Z q))) (hP : P = fun T => ∃ α, inU q (f α) T) (h : P ≤ inU q ⊤) k,
      Function.Bijective ((RC.res (G q a) hQ h).mapH k) := by
    rintro P rfl h k
    exact hZR K W Z q i hQ ι ⊤ f hf h a k
  have hPE : capU UA ∅ = fun T => ∃ α, inU q (f α) T := by
    funext T
    exact propext ⟨fun h => h.1, fun h => ⟨h, fun α hα => by simp at hα⟩⟩
  have hle : capU UA ∅ ≤ inU q ⊤ := fun T _ => htopZ T
  have hmemT := restrict_relS (G q a) (inU q ⊤) (On q i) n z hrel
  let xT : (RC (G q a) (inU q ⊤) hQ).X n := ⟨_, hmemT⟩
  have hxT : (RC (G q a) (inU q ⊤) hQ).d n xT = 0 := Subtype.ext ((rc_d_val (G q a) (inU q ⊤) hQ n xT).trans (by
    rw [CH.Mor.d_pullC, hz, map_zero]; rfl))
  have hclsT : (RC (G q a) (inU q ⊤) hQ).cls xT hxT = 0 := by
    apply (hZar _ hPE hle n).1
    rw [map_zero]
    have e : (RC.res (G q a) hQ hle).f n xT = xE := Subtype.ext (resU_restrict (G q a) hle n z)
    change (A.K ∅).cls ((RC.res (G q a) hQ hle).f n xT) _ = 0
    simp only [e]
    exact hclsE
  rw [cx_cls_eq_zero] at hclsT
  have hT := hTop K _ (G q a) (inU q ⊤) (On q i) htopZ
  cases n with
  | zero =>
    have h0 : xT = 0 := hclsT
    apply (hT 0).1.1
    rw [map_zero]
    exact congrArg Subtype.val h0
  | succ n =>
    obtain ⟨y, hy⟩ := hclsT
    obtain ⟨y₀, hy₀⟩ := (hT n).1.2 y.1
    refine ⟨y₀, ((hT n).2 y₀).1 (hy₀ ▸ y.2), ?_⟩
    apply (hT (n + 1)).1.1
    rw [← CH.Mor.d_pullC, hy₀, ← rc_d_val]
    exact congrArg Subtype.val hy
end CrystallineSemistableComparison.Onto
