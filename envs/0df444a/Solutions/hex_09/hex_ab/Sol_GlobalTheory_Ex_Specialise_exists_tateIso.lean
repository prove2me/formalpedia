-- Prove2me | solution 1 for GlobalTheory.Ex.Specialise.exists_tateIso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:51:19.489036+00:00
-- url     : https://prove2.me/submissions/e868bcdd-c2dc-4b5b-8f9b-b72db925b58a

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisationExtendsOverDvrGoodReductionStatement
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_45.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnitOfPowEqOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMaps
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_b0.hex_f5.Thm_GlobalTheory_Ex_Specialise_exists_eq_smul_of_dvd
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_68.hex_71.Thm_GlobalTheory_Ex_Specialise_map_unitOn
import Theorems.hex_43.hex_13.Thm_GlobalTheory_Ex_Specialise_preHom_bijective
import Theorems.hex_90.hex_b9.Thm_GlobalTheory_Ex_Specialise_unitOn_bijective
import Theorems.hex_d0.hex_4c.Thm_GlobalTheory_Ex_charZero_of_isPrimitiveRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Specialise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem solution (h₁ : Laws) {B : Scheme.{0}} [IsLocallyNoetherian B] (P : PolAV B) (act : 𝓞 E → (P.A ⟶ P.A))
    {C κ : Type} [Field C] [IsAlgClosed C] [Field κ] [IsAlgClosed κ] [CharZero κ] (S : ValuationSubring C)
    (res : S →+* κ) {s : Sp S ⟶ B} {x : Sp C ⟶ B} {y : Sp κ ⟶ B} (hx : spMap S.subtype ≫ s = x)
    (hy : spMap res ≫ s = y)
    (I : TateIso D C (Over.mk x ⟶ P.A) (fun a g => g ≫ act a) (fun n g g' c => WeilIs P.A P.L n g g' (unitOn c))) :
    ∃ (I' : TateIso D κ (Over.mk y ⟶ P.A) (fun a g => g ≫ act a) (fun n g g' c => WeilIs P.A P.L n g g' (unitOn c)))
      (ev : ℕ → D.La → (Over.mk s ⟶ P.A)),
      (∀ n a, (Over.homMk (spMap S.subtype) hx : Over.mk x ⟶ Over.mk s) ≫ ev n a = I.ev n a) ∧
      (∀ n a, (Over.homMk (spMap res) hy : Over.mk y ⟶ Over.mk s) ≫ ev n a = I'.ev n a) ∧
      ∀ n, 0 < n → ∀ z : S, (z : C) = I.ζ n → (I'.ζ n : κ) = res z := by
  haveI := P.isAb.proper
  haveI : CharZero C := charZero_of_isPrimitiveRoot I.ζ_prim
  let jx : Over.mk x ⟶ Over.mk s := Over.homMk (spMap S.subtype) hx
  let jy : Over.mk y ⟶ Over.mk s := Over.homMk (spMap res) hy
  let e : (Over.mk s ⟶ P.A) ≃* (Over.mk x ⟶ P.A) := MulEquiv.ofBijective _ (preHom_bijective P.A S hx)
  have he : ∀ a, e a = jx ≫ a := fun _ => rfl
  let r : (Over.mk s ⟶ P.A) →* (Over.mk y ⟶ P.A) := preHom jy
  let F : (Over.mk x ⟶ P.A) →* (Over.mk y ⟶ P.A) := r.comp e.symm.toMonoidHom
  have hF : ∀ a, F (e a) = jy ≫ a := fun a => congrArg r (e.symm_apply_apply a)
  have hz : ∀ n : ℕ, ∃ u : Sˣ, 0 < n → Units.map S.subtype.toMonoidHom u = I.ζ n ∧
      IsPrimitiveRoot (Units.map res.toMonoidHom u) n := fun n => by
    by_cases hn : 0 < n
    · obtain ⟨u, hu⟩ := exists_root S res hn (I.ζ_prim n hn)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hn⟩
  choose ζ hζ using hz
  have hi : Function.Injective (Units.map S.subtype.toMonoidHom) := Units.map_injective Subtype.val_injective
  have hw : ∀ (n : ℕ) a b (c : Sˣ), a ^ n = 1 → b ^ n = 1 →
      WeilIs P.A P.L n a b (unitOn (Units.map S.subtype.toMonoidHom c)) →
      WeilIs P.A P.L n (F a) (F b) (unitOn (Units.map res.toMonoidHom c)) := fun n a b c ha hb H => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨d, hd, -⟩ := (h₁.weil B P n (Over.mk s)).1 a b (e.injective (by rw [map_pow, ha, map_one]))
      (e.injective (by rw [map_pow, hb, map_one]))
    obtain ⟨u, rfl⟩ := unitOn_bijective.2 d
    have q := CommPairing.weilIs_pull h₁.globalFns P.isAb P.isLB jx hd
    have q' := CommPairing.weilIs_pull h₁.globalFns P.isAb P.isLB jy hd
    have e₁ := ((h₁.weil B P n (Over.mk x)).1 _ _ ha hb).unique q H
    obtain rfl : u = c := hi (unitOn_bijective.1 ((map_unitOn _ _).symm.trans e₁))
    rw [hF, hF, ← map_unitOn]
    exact q'
  have ht : ∀ n, 0 < n → ∀ a, I.ev n a ^ n = 1 := fun n hn a => (I.onto n hn _).2 ⟨a, rfl⟩
  have ht' : ∀ n, 0 < n → ∀ a, F (I.ev n a) ^ n = 1 := fun n hn a => by rw [← map_pow, ht n hn, map_one]
  have hiso : ∀ n : ℕ, 0 < n → ∀ a b, WeilIs P.A P.L n (F (I.ev n a)) (F (I.ev n b))
      (unitOn (Units.map res.toMonoidHom (ζ n) ^ D.EF a b)) := fun n hn a b => by
    rw [← map_zpow]
    refine hw n _ _ _ (ht n hn a) (ht n hn b) ?_
    rw [map_zpow, (hζ n hn).1]
    exact I.isom n hn a b
  have hker : ∀ n, 0 < n → ∀ a, F (I.ev n a) = 1 → ∃ b, a = n • b := fun n hn a ha =>
    exists_eq_smul_of_dvd D hn fun b => by
      have q := hiso n hn a b
      rw [ha] at q
      have q₂ := (h₁.weil B P n (Over.mk y)).2.1 _ _ _ _ _ q q
      rw [_root_.mul_one] at q₂
      have q₃ := ((h₁.weil B P n (Over.mk y)).1 _ _ (one_pow n) (ht' n hn b)).unique q₂ q
      have q₄ := mul_eq_left.1 q₃
      exact ((hζ n hn).2.zpow_eq_one_iff_dvd _).1 (unitOn_bijective.1 (q₄.trans (map_one _).symm))
  refine ⟨{ ζ := fun n => Units.map res.toMonoidHom (ζ n)
            ζ_prim := fun n hn => (hζ n hn).2
            ζ_pow := fun n m hn hm => ?_
            ev := fun n a => F (I.ev n a)
            add := fun n a b => by rw [I.add, map_mul]
            lin := fun n c a => ?_
            ker := fun n hn a => ⟨hker n hn a, fun h => by rw [(I.ker n hn a).2 h, map_one]⟩
            onto := fun n hn z => ⟨fun hz => ?_, fun ⟨a, ha⟩ => ha ▸ ht' n hn a⟩
            tower := fun n m hn hm a => by rw [← map_pow, I.tower n m hn hm]
            isom := hiso }, fun n a => e.symm (I.ev n a), fun n a => e.apply_symm_apply _, fun _ _ => rfl,
    fun n hn z hz => ?_⟩
  · rw [← map_pow]
    congr 1
    apply hi
    rw [map_pow, (hζ _ (Nat.mul_pos hn hm)).1, (hζ n hn).1, I.ζ_pow n m hn hm]
  · rw [I.lin]
    obtain ⟨g, hg⟩ := e.surjective (I.ev n a)
    rw [← hg, hF, he, Category.assoc, ← he, hF, Category.assoc]
  · have c₁ := (h₁.mulN B P n hn).2.2.2.2 C x (Nat.cast_ne_zero.2 hn.ne')
    have c₂ := (h₁.mulN B P n hn).2.2.2.2 κ y (Nat.cast_ne_zero.2 hn.ne')
    let f : {g : Over.mk x ⟶ P.A // g ^ n = 1} → {g : Over.mk y ⟶ P.A // g ^ n = 1} :=
      fun g => ⟨F g.1, by rw [← map_pow, g.2, map_one]⟩
    have hf : Function.Injective f := fun a b h => by
      have h' : F a.1 = F b.1 := congrArg Subtype.val h
      obtain ⟨c, hc⟩ := (I.onto n hn (a.1 / b.1)).1 (by rw [div_pow, a.2, b.2, div_one])
      have := (I.ker n hn c).2 (hker n hn c (by rw [hc, map_div, h', div_self']))
      exact Subtype.ext (div_eq_one.1 (hc.symm.trans this))
    haveI : Finite {g : Over.mk y ⟶ P.A // g ^ n = 1} := Nat.finite_of_card_ne_zero (by rw [c₂]; positivity)
    obtain ⟨g, hg⟩ := (hf.bijective_of_nat_card_le (by rw [c₁, c₂])).2 ⟨z, hz⟩
    obtain ⟨a, ha⟩ := (I.onto n hn g.1).1 g.2
    exact ⟨a, (congrArg F ha).trans (congrArg Subtype.val hg)⟩
  · have : z = ζ n := Subtype.ext (hz.trans (congrArg Units.val (hζ n hn).1).symm)
    rw [this]
    rfl
