-- Prove2me | Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
-- name    : Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:43:09.076291+00:00
-- url     : https://prove2.me/theorems/822aba28-954f-4f8a-b621-bb35edc4f3cd
-- title:
--   Exists Chart Complex Point
-- statement:
--   Definitions and structural lemmas for Exists Chart Complex Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/ExistsChartComplexPoint.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Theorems.hex_78.hex_0b.Thm_GlobalTheory_AnArc_mem_Theta
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ToricData_gtAct_pt
import Theorems.hex_9b.hex_a8.Thm_GlobalTheory_ToricData_isAdd_pt
import Theorems.hex_d3.hex_8a.Thm_GlobalTheory_ToricData_isIota_pt
import Theorems.hex_30.hex_fe.Thm_GlobalTheory_ToricData_isZero_pt
import Theorems.hex_7e.hex_b1.Thm_GlobalTheory_ToricData_pullTop_unitOn
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_ad.hex_8c.Thm_P2M_GlobalTheory_ComplexPoints_eq_of_valAt__eq_437ab7d0d2f0
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_28.hex_19.Thm_P2M_GlobalTheory_valAt__constFn_1b31686fad50
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__id_top_2b98de8ae8d0
import Theorems.hex_e8.hex_48.Thm_P2M_GlobalTheory_valAt__one_9935cf2928d8
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y


set_option autoImplicit false
noncomputable section
namespace GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
def frameProd {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g) {K : Type} [Fintype K]
    (j : K → L.ι) (z : K → (Fin g → ℂ)) (ε : K → ℤ) : ℂ :=
  ∏ k, u.fr (j k) (z k) ^ ε k
theorem exists_chart_complexPoint {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) (x : Sp ℂ ⟶ X) :
    ∃ i, ⊤ ≤ x ⁻¹ᵁ L.U i :=
  (exists_chart hL (x (default : PrimeSpectrum ℂ))).imp fun _ h => (top_le_preimage_iff_mem x _).2 h
section Dict
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
structure GtDict [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (D₀ : Out.DegPre ℂ)
    [Module O D₀.X] (oa : D₀.OAct O) where

  A : AnArc O

  eX : A.X ≃ₗ[O] D₀.X

  u : HolUnif D₀.P.A D₀.P.L A.gB

  lam_eq : u.Λ = A.abelian₂

  isAH : u.IsAH A.Hm fun l => A.chi ⟨l, lam_eq.le l.2⟩

  isRig : u.IsRig D₀.rig

  ex_act : ∀ (a : O) z, u.ex (A.F a z) = u.ex z ≫ oa.onB.act a

  ex_ct : ∀ x, u.ex (A.ct x) = D₀.c (eX x)

  psi_val : ∀ x (j : PUnit → D₀.P.L.ι), ⊤ ≤ (u.ex (A.ct x)).left ⁻¹ᵁ D₀.P.L.U (j PUnit.unit) →
    valAt' (Out.jFK (R := ℂ) ℂ) _ ((D₀.psi (eX x)).s j).val = A.psi x * (u.fr (j PUnit.unit) (A.ct x))⁻¹

  ex₀ : A.V → Out.GtPtF D₀ ℂ

  ex₀_b : ∀ v, (ex₀ v).b = toUnit _ ≫ u.ex v.2

  chi_val : ∀ v x j, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (ex₀ v).b (eX x)) j →
    chiVal (ex₀ v) (eX x) j = eTwoPi (v.1 x) * frameProd u j ![A.ct x + v.2, A.ct x, v.2, 0] Out.DegPre.gtε

  add : ∀ v v', (ex₀ v).IsAdd (ex₀ v') (ex₀ (v + v'))

  onto : Function.Surjective ex₀

  lin : ∀ (a : O) v, GtAct oa a (ex₀ v) (ex₀ (A.actV a v))

  ker : ∀ v, (ex₀ v).IsZero ↔ ∃ la : A.La, la.y = 0 ∧ v = A.P0 la

  iota : ∀ la : A.La, Out.GtPtF.IsIota (eX la.y) (ex₀ (A.P0 la))
namespace GtDict
variable {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
def IsFamFn (j : ℕ) (α : d.A.X) (s : D₀.SecB j (d.eX α)) (θ : (Fin d.A.gB → ℂ) → ℂ) : Prop :=
  ∀ z (i : Fin 4 → D₀.P.L.ι), ⊤ ≤ (d.u.ex z).left ⁻¹ᵁ LB.wchart D₀.P.L (D₀.famφB (d.eX α)) i →
    valAt' (d.u.ex z).left _ (s.f i) = θ z * frameProd d.u i ![z, z + d.A.ct α, d.A.ct α, 0] (Out.DegPre.famε j)
structure SecFn where

  fn : ∀ (j : ℕ) [NeZero j] (α : d.A.X), D₀.SecB j (d.eX α) ≃ d.A.Theta j α

  fn_val : ∀ (j : ℕ) [NeZero j] α s, d.IsFamFn j α s (fn j α s)
theorem isZero_ex₀_zero : (d.ex₀ 0).IsZero := (d.ker 0).2 ⟨0, rfl, (map_zero _).symm⟩
theorem isNsmul_ex₀ (k : ℕ) (v : d.A.V) : Out.GtPtF.IsNsmul k (d.ex₀ v) (d.ex₀ (k • v)) :=
  ⟨fun i => d.ex₀ ((i : ℕ) • v), by simpa using d.isZero_ex₀_zero,
    fun i => by simpa [succ_nsmul] using d.add ((i : ℕ) • v) v, rfl⟩
def qk (k : ℕ) [NeZero k] (la : d.A.La) : Out.QkPt D₀ ℂ k where
  y := d.eX la.y
  g := d.ex₀ ((k : ℂ)⁻¹ • d.A.P0 la)
  eq := ⟨d.ex₀ (d.A.P0 la), by
    have := d.isNsmul_ex₀ k ((k : ℂ)⁻¹ • d.A.P0 la)
    rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (NeZero.ne k))] at this, d.iota la⟩
@[simp] theorem qk_y (k : ℕ) [NeZero k] (la : d.A.La) : (d.qk k la).y = d.eX la.y := rfl
@[simp] theorem qk_g (k : ℕ) [NeZero k] (la : d.A.La) : (d.qk k la).g = d.ex₀ ((k : ℂ)⁻¹ • d.A.P0 la) := rfl
def fn₁ (th : D₀.P.L.Sec) (z : Fin d.A.gB → ℂ) : ℂ :=
  valAt' (d.u.ex z).left _ (th.f (exists_chart_complexPoint D₀.P.isLB (d.u.ex z).left).choose) /
    d.u.fr (exists_chart_complexPoint D₀.P.isLB (d.u.ex z).left).choose z
variable {d}
end GtDict
end Dict
namespace ToricDict
open ToricData Out.Inh Out.InhTate
theorem valAt'_gv_unitOn (t : ℂˣ) {W : (Sp ℂ).Opens} (h : ⊤ ≤ W) : valAt' (𝟙 (Sp ℂ)) W (gv (unitOn t) W).val = t :=
  (valAt'_res (𝟙 (Sp ℂ)) le_top _ h).trans (valAt'_id_top _)
def expChar {X : Type} [AddCommGroup X] (l : X →+ ℂ) : Multiplicative X →* ℂˣ :=
  MonoidHom.mk' (fun x => Units.mk0 (eTwoPi (l x.toAdd)) (AnArc.e_ne_zero _)) fun a b =>
    Units.ext (by simp [AnArc.e_add])
@[simp] theorem expChar_apply {X : Type} [AddCommGroup X] (l : X →+ ℂ) (x : X) :
    (expChar l (Multiplicative.ofAdd x) : ℂ) = eTwoPi (l x) := rfl
theorem expChar_surjective {X : Type} [AddCommGroup X] [Module.Free ℤ X] :
    Function.Surjective (expChar (X := X)) := by
  intro t
  let f : ℂ →ₗ[ℤ] Additive ℂˣ := (AddMonoidHom.toMultiplicativeLeft.symm (expChar (AddMonoidHom.id ℂ))).toIntLinearMap
  have hf : Function.Surjective f := fun a => ⟨Complex.log (Additive.toMul a : ℂˣ) / (2 * Real.pi * Complex.I), by
    refine Units.ext ?_
    change eTwoPi (Complex.log (Additive.toMul a : ℂˣ) / (2 * Real.pi * Complex.I)) = (Additive.toMul a : ℂˣ)
    rw [eTwoPi, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log (Units.ne_zero _)]⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f (AddMonoidHom.toMultiplicativeLeft.symm t).toIntLinearMap hf
  exact ⟨l.toAddMonoidHom, MonoidHom.ext fun x => LinearMap.congr_fun hl x.toAdd⟩
theorem expChar_eq_one_iff {X : Type} [AddCommGroup X] (l : X →+ ℂ) :
    expChar l = 1 ↔ ∃ n : X →+ ℤ, ∀ x, l x = n x := by
  constructor
  · intro h
    have : ∀ x, ∃ n : ℤ, l x = n := fun x => by
      have h1 : eTwoPi (l x) = 1 := congrArg Units.val (DFunLike.congr_fun h (Multiplicative.ofAdd x))
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      exact ⟨n, mul_left_cancel₀ Complex.two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩
    choose n hn using this
    refine ⟨AddMonoidHom.mk' n fun a b => ?_, hn⟩
    exact_mod_cast (hn (a + b)).symm.trans ((map_add l a b).trans (congrArg₂ (· + ·) (hn a) (hn b)))
  · rintro ⟨n, hn⟩
    exact MonoidHom.ext fun x => Units.ext (by
      change eTwoPi (l x.toAdd) = 1
      rw [hn, AnArc.e_intCast])
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O) [IsEmpty (Fin A.gB)]
def zeroUnif : HolUnif (zeroPolAV (Sp ℂ)).A (zeroPolAV (Sp ℂ)).L A.gB where
  ex _ := η[(zeroPolAV (Sp ℂ)).A]
  ex_add _ _ := toUnit_unique _ _
  ex_onto _ := ⟨0, toUnit_unique _ _⟩
  Λ := A.abelian₂
  ker z := ⟨fun _ => Subsingleton.elim 0 z ▸ zero_mem _, fun _ => toUnit_unique _ _⟩
  discrete := A.discrete
  full := A.full
  hol _ _ := ⟨isOpen_discrete _, differentiableOn_const _⟩
  fr _ _ := 1
  fr_hol _ := differentiableOn_const _
  fr_ne _ _ _ := one_ne_zero
  fr_compat _ _ _ h := ((_root_.mul_one _).trans (valAt'_one _ h)).symm
theorem frameProd_zeroUnif {K : Type} [Fintype K] (j z) (ε : K → ℤ) : frameProd (zeroUnif A) j z ε = 1 :=
  Finset.prod_eq_one fun _ _ => one_zpow _
theorem lam_eq_zero (l : A.abelian₂) : l = 0 := Subtype.ext (Subsingleton.elim _ _)
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  (q : A.X → (FractionRing ℂ)ˣ) (hq : ∀ x, algebraMap (FractionRing ℂ) ℂ (q x) = A.psi x)
  (h : ∀ (a : O) y z, polar q (a • y) z = polar q y (star a • z))
def dict : GtDict (toricPre ℂ A.X q) (toricOAct q O h) where
  A := A
  eX := LinearEquiv.refl O A.X
  u := zeroUnif A
  lam_eq := rfl
  isAH := ⟨A.Hm_herm, A.Hm_pos, fun _ => A.chi_norm _, fun l i z _ => by
    change (1 : ℂ) = A.ah l z * 1
    rw [lam_eq_zero A l]
    simp [AnArc.ah]⟩
  isRig j hj := (valAt'_gv_unitOn 1 hj).symm.trans (by rw [unitOn_one]; rfl)
  ex_act _ _ := toUnit_unique _ _
  ex_ct _ := toUnit_unique _ _
  psi_val x j _ := by
    change valAt' (Out.jFK (R := ℂ) ℂ) _ (gv (unitOn (q x)) _).val = A.psi x * (1 : ℂ)⁻¹
    rw [inv_one, _root_.mul_one, ← hq]
    refine (valAt'_res _ le_top _ (le_top.trans_eq ?_)).trans ?_
    · exact (congrArg (Out.jFK (R := ℂ) ℂ ⁻¹ᵁ ·) (wchart_triv _ _)).symm
    · have := valAt'_comp (𝟙 (Sp ℂ)) (Out.jFK (R := ℂ) ℂ) ⊤ (unitOn (q x)).val
      rw [Category.id_comp] at this
      rw [← this]
      exact (congrArg (fun t : Γ(Sp ℂ, ⊤)ˣ => valAt' (𝟙 (Sp ℂ)) ⊤ t.val) (pullTop_unitOn _ (q x))).trans
        (valAt'_id_top _)
  ex₀ v := pt q ℂ (expChar v.1)
  ex₀_b _ := rfl
  chi_val v x j hj := (valAt'_gv_unitOn _ hj).trans
    ((_root_.mul_one _).symm.trans (congrArg _ (frameProd_zeroUnif A _ _ _).symm))
  add v v' := (isAdd_pt q ℂ _ _ _).2 (MonoidHom.ext fun x => Units.ext (AnArc.e_add _ _))
  onto g := by
    obtain ⟨t, rfl⟩ := (pt_bijective q ℂ).2 g
    obtain ⟨l, rfl⟩ := expChar_surjective t
    exact ⟨(l, 0), rfl⟩
  lin a v := (gtAct_pt q ℂ O h a _ _).2 fun _ => rfl
  ker v := (isZero_pt q ℂ _).trans ((expChar_eq_one_iff _).trans
    ⟨fun ⟨n, hn⟩ => ⟨AnArc.La.mk 0 n 0, rfl, Prod.ext (AddMonoidHom.ext fun x => by simp [hn]) (Subsingleton.elim _ _)⟩,
      fun ⟨la, h0, e⟩ => ⟨la.n, fun x => by simp [e, h0, lam_eq_zero A la.l]⟩⟩)
  iota la := (isIota_pt q ℂ la.y _).2 fun x => by
    have h1 := (A.psi la.y).ne_zero
    have h2 := (A.psi x).ne_zero
    simp [polar, hq, A.psi_add, lam_eq_zero A la.l, AnArc.e_add]
    field_simp
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] in

theorem mem_Theta (j : ℕ) (α : A.X) (θ : (Fin A.gB → ℂ) → ℂ) : θ ∈ A.Theta j α :=
  ⟨by
    rw [show θ = fun _ => θ 0 from funext fun z => congrArg θ (Subsingleton.elim _ _)]
    exact differentiable_const _, fun l z => by simp [lam_eq_zero A l, AnArc.ah]⟩
def secFn : (dict A q hq h).SecFn where
  fn j _ α := Equiv.ofBijective
    (fun s => ⟨fun _ => valAt' (𝟙 (Sp ℂ)) _ (s.f fun _ => PUnit.unit), mem_Theta A j α _⟩) (by
      constructor
      · rintro ⟨f, _⟩ ⟨f', _⟩ e
        have e' := congrFun (congrArg Subtype.val e) 0
        congr 1
        funext i
        refine ComplexPoints.eq_of_valAt'_eq (𝟙 (Sp ℂ)) _ _ _ fun x hx _ => ?_
        obtain rfl : x = 𝟙 _ := (Category.comp_id _).symm.trans hx
        exact e'
      · intro θ
        refine ⟨⟨fun i => constFn (𝟙 (Sp ℂ)) _ (θ.1 0), fun i i' => ?_⟩, Subtype.ext (funext fun z => ?_)⟩
        · obtain rfl : i = i' := funext fun _ => rfl
          erw [linComb_triv_g]
          exact (_root_.one_mul _).symm
        · exact (valAt'_constFn _ _ (Category.comp_id _) _ _ (wchart_triv _ _).ge).trans
            (congrArg θ.1 (Subsingleton.elim (α := Fin A.gB → ℂ) _ _)))
  fn_val j _ α s z i _ :=
    (_root_.mul_one _).symm.trans (congrArg _ (frameProd_zeroUnif A _ _ _).symm)
def psiFrac (x : A.X) : (FractionRing ℂ)ˣ := Units.map (algebraMap ℂ (FractionRing ℂ)).toMonoidHom (A.psi x)
omit [IsEmpty (Fin A.gB)] in

theorem algebraMap_psiFrac (x : A.X) : algebraMap (FractionRing ℂ) ℂ (psiFrac A x) = A.psi x :=
  (IsScalarTower.algebraMap_apply ℂ (FractionRing ℂ) ℂ _).symm
omit [IsEmpty (Fin A.gB)] [IsScalarTower ℂ (FractionRing ℂ) ℂ] in
include hq in

theorem polar_bal (a : O) (y z : A.X) : polar q (a • y) z = polar q y (star a • z) := by
  have key : ∀ y z, algebraMap (FractionRing ℂ) ℂ (polar q y z) = eTwoPi (A.T y z) := fun y z => by
    have h1 := (A.psi y).ne_zero
    have h2 := (A.psi z).ne_zero
    simp [polar, hq, A.psi_add]
    field_simp
  exact Units.ext ((algebraMap (FractionRing ℂ) ℂ).injective (by rw [key, key, A.T_adj]))
instance (τ₀ : ℂ) : IsEmpty (Fin (AnArc.tate τ₀).gB) := inferInstanceAs (IsEmpty (Fin 0))
def tate (τ₀ : ℂ) : GtDict (toricPre ℂ (AnArc.tate τ₀).X (psiFrac (AnArc.tate τ₀)))
    (toricOAct _ ℤ (polar_bal (AnArc.tate τ₀) _ (algebraMap_psiFrac _))) :=
  dict _ _ (algebraMap_psiFrac _) _
example (τ₀ : ℂ) : Nonempty (tate τ₀).SecFn := ⟨secFn _ _ _ _⟩
example (τ₀ : ℂ) : ¬ ((tate τ₀).ex₀ ((2 : ℂ)⁻¹ • Int.castAddHom ℂ, 0)).IsZero := by
  intro h
  obtain ⟨n, hn⟩ := (expChar_eq_one_iff _).1 ((isZero_pt _ ℂ _).1 h)
  have h1 : (2 : ℂ)⁻¹ * ((1 : ℤ) : ℂ) = n (1 : ℤ) := hn (1 : ℤ)
  have h2 : ((2 * n (1 : ℤ) : ℤ) : ℂ) = (1 : ℤ) := by push_cast at h1 ⊢; rw [← h1]; norm_num
  have h3 := Int.cast_injective h2
  omega
end ToricDict
end GlobalTheory


