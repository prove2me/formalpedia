-- Prove2me | solution 1 for GlobalTheory.PeriodPoint.exists_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:04:01.135179+00:00
-- url     : https://prove2.me/submissions/6e197f6a-6a8d-4069-8d0e-0d9e17d3e503

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_7c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_HolFamilyOfIsPullback
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsConstOfCover
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsOfDouble
import Theorems.hex_a1.hex_c2.Thm_GlobalTheory_PeriodPoint_exists_form
import Theorems.hex_c1.hex_3c.Thm_GlobalTheory_PeriodPoint_weilIs_of_isAH
import Theorems.hex_82.hex_cc.Thm_GlobalTheory_PeriodPoint_cls_of_lam_eq
import Theorems.hex_c9.hex_35.Thm_GlobalTheory_PeriodPoint_weilIs_of_double
import Theorems.hex_06.hex_32.Thm_GlobalTheory_PeriodPoint_exists_act
import Theorems.hex_d5.hex_45.Thm_GlobalTheory_PeriodPoint_ex_pow
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_85.hex_e4.Thm_GlobalTheory_CechPic_sym_of_isSymmetric
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PeriodPoint
open CechPic
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PeriodPoint
theorem _root_.solution (laws : Out.Laws) (cube : (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen)) (tor : (∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ) (Ef : LinearMap.BilinForm ℤ Λ), DiscreteTopology Λ → Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.IsHermitian → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) → (∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) → Function.Bijective Ef → ∃ (P : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L g) (χ : u.Λ → ℂ), P.g = g ∧ u.Λ = Λ ∧ u.IsAH Hm χ ∧ (∀ v, IsTangent v → ∃! w, u.IsDiff w v) ∧ (∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v))) (hom : (∀ (P P' : Out.PolAV (Sp ℂ)) (g : ℕ) (u : HolUnif P.A P.L g) (u' : HolUnif P'.A P'.L g) (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)), P.g = g → P'.g = g → (∀ z ∈ u.Λ, F z ∈ u'.Λ) → ∃ f : P.A ⟶ P'.A, IsMonHom f ∧ ∀ z, u'.ex (F z) = u.ex z ≫ f))
    (adjW : (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (P : Out.PolAV (Sp k)) (a a' : P.A ⟶ P.A), IsMonHom a → IsMonHom a' → (∀ (n : ℕ) (x y : 𝟙_ (Over (Sp k)) ⟶ P.A) (c : Γ((𝟙_ (Over (Sp k))).left, ⊤)ˣ), 0 < n → x ^ n = 1 → y ^ n = 1 → Out.WeilIs P.A P.L n (x ≫ a) y c → Out.WeilIs P.A P.L n x (y ≫ a') c) → LBIso (cubeLB P.A ![fst P.A P.A ≫ a, snd P.A P.A] P.L) (cubeLB P.A ![fst P.A P.A, snd P.A P.A ≫ a'] P.L))) (prim : (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (B : Over S) [GrpObj B] [IsCommMonObj B] (act : OAct (𝓞 E) B) (M : LB B.left), IsAbelianScheme B → M.IsLB → (∃ t : LB.Gen (Theta B M), t.IsGen) → (∀ a, LBIso (cubeLB B ![fst B B ≫ act.act a, snd B B] M) (cubeLB B ![fst B B, snd B B ≫ act.act (H.bar a)] M)) → ∃ (PP : RigLB B) (_ : CubicalStr B PP), PP.IsSymmetric ∧ LBIso PP.L (cubeLB B ![𝟙 B, act.act H.w0] M) ∧ LBIso (abelian₂ B PP.L) (abelian₂ B M) ∧ LBIso PP.L (cubeLB B ![𝟙 B, act.act H.w0] PP.L) ∧ ∀ a, LBIso (cubeLB B ![fst B B ≫ act.act a, snd B B] PP.L) (cubeLB B ![fst B B, snd B B ≫ act.act (H.bar a)] PP.L))) (princ : (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (P : Out.PolAV (Sp k)) (n : ℕ) (B : Over (Sp k)) [GrpObj B] (ψ : P.A ⟶ B) (M : LB B.left), 0 < n → IsAbelianScheme B → M.IsLB → IsMonHom ψ → IsFinite ψ.left → Etale ψ.left → Surjective ψ.left → Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ P.A // x ≫ ψ = 1} = n ^ P.g → LBIso (abelian₂ P.A (lbPow P.L n)) (abelian₂ P.A (M.pull ψ.left)) → Out.KTriv B M)) (amp : (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (A B : Over S) [GrpObj A] [GrpObj B] (ψ : A ⟶ B) (M : LB B.left) (n : ℕ), 0 < n → IsAbelianScheme A → IsAbelianScheme B → M.IsLB → IsFinite ψ.left → (Out.RelAmple B M → Out.RelAmple A (M.pull ψ.left)) ∧ (Out.RelAmple B (lbPow M n) ↔ Out.RelAmple B M) ∧ (Flat ψ.left → Surjective ψ.left → Out.RelAmple A (M.pull ψ.left) → Out.RelAmple B M) ∧ ∀ M' : LB B.left, M'.IsLB → LBIso M M' → Out.RelAmple B M → Out.RelAmple B M'))
    {H : Host E} (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P) :
    ∃ (t : SAB H (Sp ℂ)) (L : LB t.G.left) (u : HolUnif t.G L g), IsAbelianScheme t.G ∧
      SmoothOfRelativeDimension g t.G.hom ∧ Out.RelAmple t.G t.PP.L ∧ Out.KTriv t.G t.PP.L ∧
      (∀ v, IsTangent v → ∃! w, u.IsDiff w v) ∧ (∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) ∧
      (∀ z, u.ex z = 1 ↔ z ∈ P.range) ∧
      (∀ (a : 𝓞 E) z, u.ex (fun k => ty k (a : E) * z k) = u.ex z ≫ t.act.act a) ∧
      ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k →
        (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
        Out.WeilIs t.G t.PP.L k (u.ex ((k : ℂ)⁻¹ • P a)) (u.ex ((k : ℂ)⁻¹ • P b)) (unitOn c) := by
  obtain ⟨hlin, hinj, hdisc, hspan, Hm, hH, hpos, him⟩ := hP
  have hE : ∀ (Λ : Submodule ℤ (Fin g → ℂ)), (∀ z, z ∈ Λ ↔ z ∈ P.range) → ∃ Ef : LinearMap.BilinForm ℤ Λ,
      Function.Bijective Ef ∧ (∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) ∧
      ∀ a b (ha : P a ∈ Λ) (hb : P b ∈ Λ), Ef ⟨P a, ha⟩ ⟨P b, hb⟩ = D.EF a b := fun Λ hΛ => by
    obtain ⟨Ef, h₁, h₂⟩ := exists_form P hinj D.EF D.unimod Λ hΛ
    refine ⟨Ef, h₁, ?_, h₂⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (hΛ a).1 ha
    obtain ⟨b, rfl⟩ := (hΛ b).1 hb
    rw [h₂, him]
  obtain ⟨Ef₀, hb₀, hi₀, -⟩ := hE P.range.toIntSubmodule fun _ => Iff.rfl
  obtain ⟨Q, u, χ, hg, hΛ, hAH, ht₁, ht₂⟩ := tor g P.range.toIntSubmodule Hm Ef₀ hdisc hspan hH hpos hi₀ hb₀
  have hmem : ∀ z, z ∈ u.Λ ↔ z ∈ P.range := fun z => by rw [hΛ]; rfl
  obtain ⟨Ef, -, hi, hEf⟩ := hE u.Λ hmem
  have hker : ∀ z, u.ex z = 1 ↔ z ∈ P.range := fun z => (u.ker z).trans (hmem z)
  have hW : ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
      Out.WeilIs Q.A Q.L k (u.ex ((k : ℂ)⁻¹ • P a)) (u.ex ((k : ℂ)⁻¹ • P b)) (unitOn c) := fun k a b c hk hc =>
    weilIs_of_isAH laws Q hg u hAH Ef hi k ⟨P a, (hmem _).2 ⟨a, rfl⟩⟩ ⟨P b, (hmem _).2 ⟨b, rfl⟩⟩ c hk (by rwa [hEf])
  obtain ⟨act, hact⟩ := exists_act hom Q hg u ty fun a z hz => by
    obtain ⟨x, rfl⟩ := (hmem z).1 hz
    exact (hmem _).2 ⟨a • x, funext (hlin a x)⟩
  have hact' : ∀ (a : 𝓞 E) (s : ℂ) x, u.ex (s • P x) ≫ act.act a = u.ex (s • P (a • x)) := fun a s x => by
    rw [← hact]; congr 1; funext k
    simp only [Pi.smul_apply, hlin, smul_eq_mul]; ring
  have htors : ∀ (n : ℕ) (x : 𝟙_ (Over (Sp ℂ)) ⟶ Q.A), 0 < n → x ^ n = 1 → ∃ a, x = u.ex ((n : ℂ)⁻¹ • P a) := by
    intro n x hn hx
    obtain ⟨z, rfl⟩ := u.ex_onto x
    rw [ex_pow, hker] at hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, ?_⟩
    rw [ha, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn.ne')]
  have hA := Q.isAb
  have := hA.comm
  have adj : ∀ a, LBIso (cubeLB Q.A ![fst Q.A Q.A ≫ act.act a, snd Q.A Q.A] Q.L)
      (cubeLB Q.A ![fst Q.A Q.A, snd Q.A Q.A ≫ act.act (H.bar a)] Q.L) := fun a => by
    refine adjW ℂ Q _ _ (act.hom a) (act.hom _) fun n x y c hn hx hy hc => ?_
    obtain ⟨x, rfl⟩ := htors n x hn hx
    obtain ⟨y, rfl⟩ := htors n y hn hy
    rw [hact'] at hc ⊢
    let c₀ : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero (-(2 * Real.pi * Complex.I) * (D.EF (a • x) y : ℂ) / n))
    rw [CommutatorPairing.weilIs_unique laws.globalFns hA Q.isLB hc (hW n _ _ c₀ hn rfl)]
    exact hW n _ _ c₀ hn (by rw [← D.adj]; rfl)
  have hΘ := cube _ Q Q.L Q.isLB
  obtain ⟨PP, cub, hsym, -, hlam, hprim, hadj⟩ := prim E H _ Q.A act Q.L hA Q.isLB hΘ adj
  obtain ⟨h₂, h₄⟩ := cls_of_lam_eq laws Q hΘ PP hsym hlam
  have hL := Q.isLB
  have hP' := PP.isLB
  have hid : IsFinite (𝟙 Q.A : Q.A ⟶ Q.A).left := by rw [Over.id_left]; infer_instance
  have hpow : ∀ (M : LB Q.A.left), M.IsLB → ∀ n, (lbPow M n).IsLB := fun M hM n => LB.isLB_linComb hM _ _
  have a₁ : Out.RelAmple Q.A (lbPow Q.L 2) := (amp _ Q.A Q.A (𝟙 _) Q.L 2 two_pos hA hA hL hid).2.1.2 Q.ample
  have a₂ : Out.RelAmple Q.A (lbPow PP.L 2) :=
    (amp _ Q.A Q.A (𝟙 _) _ 1 one_pos hA hA (hpow _ hL 2) hid).2.2.2 _ (hpow _ hP' 2)
      (by rw [← cls_eq_iff (hpow _ hL 2) (hpow _ hP' 2), cls_lbPow hL, cls_lbPow hP', h₂]) a₁
  have a₃ : Out.RelAmple Q.A PP.L := (amp _ Q.A Q.A (𝟙 _) PP.L 2 two_pos hA hA hP' hid).2.1.1 a₂
  have a₄ : Out.KTriv Q.A PP.L := by
    refine princ ℂ Q 1 Q.A (𝟙 _) PP.L one_pos hA hP' inferInstance hid (by rw [Over.id_left]; infer_instance)
      (by rw [Over.id_left]; infer_instance) (by simp) ?_
    refine (cls_eq_iff (LB.isLB_linComb (hpow _ hL 1) _ _) (LB.isLB_linComb (pull_isLB hP' _) _ _)).1 ?_
    refine (cls_cube_two (hpow _ hL 1) _ _ _).trans (Eq.trans ?_ (cls_cube_two (pull_isLB hP' _) _ _ _).symm)
    rw [cls_lbPow hL, cls_pull hP', Over.id_left, pull_id, one_nsmul]
    have h₁ := (cls_eq_iff (LB.isLB_linComb hP' _ _) (LB.isLB_linComb hL _ _)).2 hlam
    exact ((cls_cube_two hP' _ _ _).symm.trans (h₁.trans (cls_cube_two hL _ _ _))).symm
  let Q' : Out.PolAV (Sp ℂ) :=
    { A := Q.A, isAb := hA, g := Q.g, smoothDim := Q.smoothDim, L := PP.L, isLB := hP',
      rigid := ⟨PP.rig, PP.rigGen⟩, sym := sym_of_isSymmetric PP hsym, ample := a₃, ktriv := a₄ }
  refine ⟨{ G := Q.A, semi := isSemiAbelian_of_isAbelianScheme Q.A hA, act := act, PP := PP, cub := cub, sym := hsym,
            adj := hadj, prim := hprim }, Q.L, u, hA, hg ▸ Q.smoothDim, a₃, a₄, ht₁, ht₂, hker, hact,
    fun k a b c hk hc => ?_⟩
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hdbl : IsMonHom ((𝟙 Q.A : Q.A ⟶ Q.A) ^ 2) := laws.rigidity _ _ _ hA hA _ (by
    have e₁ : (η[Q.A] : 𝟙_ _ ⟶ Q.A) = 1 := by rw [Hom.one_def]; simp
    rw [MonObj.comp_pow, Category.comp_id, e₁, one_pow])
  have hx : ∀ a, u.ex (((k * 4 : ℕ) : ℂ)⁻¹ • P (2 • a)) ≫ (𝟙 Q.A : Q.A ⟶ Q.A) ^ 2 = u.ex ((k : ℂ)⁻¹ • P a) := fun a => by
    rw [MonObj.comp_pow, Category.comp_id, ex_pow, map_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    congr 1
    clear * - hk'
    push_cast; field_simp; norm_num
  have hx' : ∀ a, u.ex ((k : ℂ)⁻¹ • P a) ^ k = 1 := fun a => by
    rw [ex_pow, hker, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hk']
    exact ⟨a, rfl⟩
  have := weilIs_of_double laws Q Q' ((𝟙 Q.A : Q.A ⟶ Q.A) ^ 2)
    (by rw [← cls_eq_iff (hpow _ hL 4) (pull_isLB hP' _), cls_lbPow hL, cls_pull hP', h₄]) k _ _ (unitOn c)
    ((congrArg (· ^ k) (hx a)).trans (hx' a)) ((congrArg (· ^ k) (hx b)).trans (hx' b))
    (hW (k * 4) (2 • a) (2 • b) c (by positivity) (by
      rw [hc]; congr 1
      rw [map_nsmul, map_nsmul, LinearMap.smul_apply]
      clear * - hk'
      simp only [nsmul_eq_mul]
      push_cast; field_simp; ring))
  rw [hx, hx] at this
  exact this
end GlobalTheory.PeriodPoint
