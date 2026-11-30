-- Prove2me | Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:58:53.846521+00:00
-- url     : https://prove2.me/theorems/e821c977-c721-5fee-bcae-bff92919771e
-- title:
--   Summable Ev TOf QMap
-- statement:
--   Definitions and structural lemmas for Summable Ev TOf QMap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_2e.hex_fc.Thm_GlobalTheory_CubeBalance_cubN_mul
import Theorems.hex_d7.hex_94.Thm_GlobalTheory_CubeBalance_cubN_swap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_cc.hex_73.Thm_GlobalTheory_Ex_NumD_Gt_pow_s
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_8b.hex_af.Thm_GlobalTheory_Ex_NumD_Hom_rel_iff
import Theorems.hex_5f.hex_54.Thm_GlobalTheory_Ex_NumD_QT_pow_b
import Theorems.hex_83.hex_99.Thm_GlobalTheory_Ex_NumD_hom_transport
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_22.hex_30.Thm_GlobalTheory_Ex_NumD_wp_swap
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_26.hex_9d.Thm_GlobalTheory_Ex_WpPairing_s_nsmul
import Theorems.hex_b0.hex_56.Thm_GlobalTheory_Ex_WpPairing_wp_congr_left
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_Ex_WpPairing_wp_pow_left
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_8a.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
namespace GlobalTheory.SeriesCompare
section Alg
variable {O : Type} [CommRing O] {N : NumD O}
theorem wp_level {k m L : ℕ} (hL : L = k * m) (P Q : N.QT L) (p q : N.QT k) (h₁ : p.1.1 = P.1.1) (h₂ : p.1.2 = P.1.2 ^ m)
    (h₃ : Q.1.1.toAdd = m • q.1.1.toAdd) (h₄ : Q.1.2 = q.1.2) : N.wp P Q = N.wp p q := by
  have a := WpPairing.s_nsmul N P.1.2 m q.1.1.toAdd
  have b := P.1.2.pow_s m q.1.1.toAdd
  have c := CubeBalance.cubN_mul N.cub m k q.1.2.b P.1.2.b
  have d := CubeBalance.cubN_mul N.cub k m P.1.2.b q.1.2.b
  have e := CubeBalance.cubN_swap N.cub k m q.1.2.b P.1.2.b
  rw [N.QT_pow_b] at c e
  rw [mul_comm m k, ← hL] at c
  rw [← hL] at d
  rw [NumD.wp, NumD.wp, NumD.tk, NumD.tk, NumD.tk, NumD.tk, h₁, h₂, h₃, h₄, NumD.Gt.pow_b, c, d]
  have E := fun {p q : Oˣ} (e : p = q) => congrArg Additive.ofMul e
  have a := E a; have b := E b; have e := E e
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div] at a b e ⊢
  linear_combination (norm := abel) a - b - e
def cg (N : NumD O) : N.Gt →* N.Gt ⧸ N.ioHom.range := QuotientGroup.mk' _
theorem cg_eq_one {g : N.Gt} : cg N g = 1 ↔ ∃ y, g = N.io y :=
  (QuotientGroup.eq_one_iff g).trans ⟨fun ⟨y, h⟩ => ⟨y.toAdd, h.symm⟩, fun ⟨y, h⟩ => ⟨Multiplicative.ofAdd y, h.symm⟩⟩
theorem cg_pow {k : ℕ} (p : N.QT k) : cg N p.1.2 ^ k = 1 := by
  rw [← map_pow]; exact cg_eq_one.2 ⟨_, N.mem_QT.1 p.2⟩
theorem exists_rep {g : N.Gt} {d : ℕ} (h : cg N g ^ d = 1) : ∃ p : N.QT d, p.1.2 = g := by
  rw [← map_pow] at h
  obtain ⟨y, hy⟩ := cg_eq_one.1 h
  exact ⟨⟨(Multiplicative.ofAdd y, g), hy⟩, rfl⟩
theorem cg_of_qEq {k : ℕ} {p p' : N.QT k} (h : N.QEq p p') : cg N p.1.2 = cg N p'.1.2 := by
  obtain ⟨z, -, h⟩ := h
  rw [h, map_mul, cg_eq_one.2 ⟨z, rfl⟩, mul_one]
theorem qEq_iff_cg (hio : Function.Injective N.io) {k : ℕ} {p p' : N.QT k} : N.QEq p p' ↔ cg N p.1.2 = cg N p'.1.2 := by
  refine ⟨cg_of_qEq, fun h => ?_⟩
  obtain ⟨z, hz⟩ := cg_eq_one.1 (show cg N (p.1.2⁻¹ * p'.1.2) = 1 by rw [map_mul, map_inv, h, inv_mul_cancel])
  have e : p'.1.2 = p.1.2 * N.io z := by rw [← hz, mul_inv_cancel_left]
  refine ⟨z, hio ?_, e⟩
  rw [N.io_add, N.io_nsmul, ← N.mem_QT.1 p.2, ← N.mem_QT.1 p'.2, e, mul_pow]
theorem wp_congr {k : ℕ} {p p' q q' : N.QT k} (h : N.QEq p p') (h' : N.QEq q q') : N.wp p q = N.wp p' q' := by
  rw [WpPairing.wp_congr_left N h, N.wp_swap q p', WpPairing.wp_congr_left N h', ← N.wp_swap]
def up {k m L : ℕ} (hL : L = k * m) (p : N.QT k) : N.QT L :=
  ⟨(p.1.1 ^ m, p.1.2), by rw [NumD.mem_QT, hL, pow_mul, N.mem_QT.1 p.2, toAdd_pow, NumD.io_nsmul]⟩
theorem wp_level_cg (hio : Function.Injective N.io) {k m L : ℕ} (hL : L = k * m) (P Q : N.QT L) (p q : N.QT k)
    (h₂ : cg N p.1.2 = cg N P.1.2 ^ m) (h₄ : cg N Q.1.2 = cg N q.1.2) : N.wp P Q = N.wp p q := by
  let p₀ : N.QT k := ⟨(P.1.1, P.1.2 ^ m), by rw [NumD.mem_QT, ← pow_mul, mul_comm m k, ← hL]; exact N.mem_QT.1 P.2⟩
  rw [wp_congr ((N.qEq_equivalence _).refl P) ((qEq_iff_cg hio (p' := up hL q)).2 h₄),
    wp_congr ((qEq_iff_cg hio (p' := p₀)).2 (h₂.trans (map_pow _ _ _).symm)) ((N.qEq_equivalence _).refl q)]
  exact wp_level hL _ _ _ _ rfl rfl rfl rfl
end Alg
section Tower
variable {C : Type} [Field C] {N N' : NumD C} {n : ℕ} (w : TowerIso N N' n)
def Gr (x : N.Gt ⧸ N.ioHom.range) (x' : N'.Gt ⧸ N'.ioHom.range) : Prop :=
  ∃ j a, cg N a.1.2 = x ∧ cg N' (w.io j a).1.2 = x'
theorem gr_up {j j' : ℕ} (h : j ≤ j') (a : N.QT ((n ^ j) ^ 2)) :
    ∃ a' : N.QT ((n ^ j') ^ 2), cg N a'.1.2 = cg N a.1.2 ∧ cg N' (w.io j' a').1.2 = cg N' (w.io j a).1.2 := by
  induction j', h using Nat.le_induction with
  | base => exact ⟨a, rfl, rfl⟩
  | succ i _ ih =>
    obtain ⟨b, h₁, h₂⟩ := ih
    have e : (n ^ (i + 1)) ^ 2 = (n ^ i) ^ 2 * n ^ 2 := by ring
    exact ⟨up e b, h₁, (cg_of_qEq (w.incl i b (up e b) (up e (w.io i b)) rfl rfl rfl rfl)).trans h₂⟩
variable {w}
theorem Gr.common {x y x' y'} (h : Gr w x x') (h' : Gr w y y') : ∃ j a b, cg N a.1.2 = x ∧ cg N' (w.io j a).1.2 = x' ∧
    cg N b.1.2 = y ∧ cg N' (w.io j b).1.2 = y' := by
  obtain ⟨i, a, rfl, rfl⟩ := h
  obtain ⟨j, b, rfl, rfl⟩ := h'
  obtain ⟨a', h₁, h₂⟩ := gr_up w (le_max_left i j) a
  obtain ⟨b', h₃, h₄⟩ := gr_up w (le_max_right i j) b
  exact ⟨_, a', b', h₁, h₂, h₃, h₄⟩
theorem Gr.mul {x y x' y'} (h : Gr w x x') (h' : Gr w y y') : Gr w (x * y) (x' * y') := by
  obtain ⟨j, a, b, rfl, rfl, rfl, rfl⟩ := h.common h'
  exact ⟨j, a * b, map_mul _ _ _, (cg_of_qEq (w.mul j a b)).trans (map_mul _ _ _)⟩
theorem gr_one : Gr w 1 1 := by
  refine ⟨0, 1, map_one _, ?_⟩
  have := (cg_of_qEq (w.mul 0 1 1)).trans (map_mul _ _ _)
  rw [mul_one] at this
  exact left_eq_mul.1 this
theorem Gr.pow {x x'} (h : Gr w x x') (m : ℕ) : Gr w (x ^ m) (x' ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact gr_one
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h
variable (hio : Function.Injective N.io) (hio' : Function.Injective N'.io)
include hio hio'
theorem Gr.eq_iff {x y x' y'} (h : Gr w x x') (h' : Gr w y y') : x = y ↔ x' = y' := by
  obtain ⟨j, a, b, rfl, rfl, rfl, rfl⟩ := h.common h'
  rw [← qEq_iff_cg hio, ← qEq_iff_cg hio', w.eqv]
theorem Gr.pow_eq_one_iff {x x'} (h : Gr w x x') (m : ℕ) : x ^ m = 1 ↔ x' ^ m = 1 := (h.pow m).eq_iff hio hio' gr_one
theorem Gr.wp (hd : ∀ (j : ℕ) (g : N.Gt), ∃ g' : N.Gt, g' ^ n ^ j = g) {k : ℕ} {p q : N.QT k} {p' q' : N'.QT k}
    (h : Gr w (cg N p.1.2) (cg N' p'.1.2)) (h' : Gr w (cg N q.1.2) (cg N' q'.1.2)) : N'.wp p' q' = N.wp p q := by
  obtain ⟨j, a, b, a₁, a₂, b₁, b₂⟩ := h.common h'
  obtain ⟨k₀, hk⟩ := Nat.gcd_dvd_left k ((n ^ j) ^ 2)
  obtain ⟨l₀, hl⟩ := Nat.gcd_dvd_right k ((n ^ j) ^ 2)
  generalize hdd : Nat.gcd k ((n ^ j) ^ 2) = d at hk hl
  have t₁ : cg N p.1.2 ^ d = 1 := hdd ▸ pow_gcd_eq_one.2 ⟨cg_pow p, a₁ ▸ cg_pow a⟩
  have t₂ : cg N q.1.2 ^ d = 1 := hdd ▸ pow_gcd_eq_one.2 ⟨cg_pow q, b₁ ▸ cg_pow b⟩
  obtain ⟨p₁, hp₁⟩ := exists_rep t₁
  obtain ⟨q₁, hq₁⟩ := exists_rep t₂
  obtain ⟨p₁', hp₁'⟩ := exists_rep ((h.pow_eq_one_iff hio hio' d).1 t₁)
  obtain ⟨q₁', hq₁'⟩ := exists_rep ((h'.pow_eq_one_iff hio hio' d).1 t₂)
  rw [wp_level_cg hio hk p q (p₁ ^ k₀) q₁ (by rw [← hp₁, ← map_pow]; rfl) (by rw [hq₁]),
    wp_level_cg hio' hk p' q' (p₁' ^ k₀) q₁' (by rw [← hp₁', ← map_pow]; rfl) (by rw [hq₁']),
    WpPairing.wp_pow_left, WpPairing.wp_pow_left]
  congr 1
  obtain ⟨g, hg⟩ := hd (j * 2) p.1.2
  have hg' : cg N (g ^ d) ^ l₀ = cg N p.1.2 := by rw [← map_pow, ← pow_mul, ← hl, ← pow_mul, hg]
  obtain ⟨P, hP⟩ := exists_rep (g := g ^ d) (d := (n ^ j) ^ 2) (by rw [hl, mul_comm, pow_mul, hg', t₁])
  have G : Gr w (cg N P.1.2 ^ l₀) (cg N' (w.io j P).1.2 ^ l₀) := Gr.pow ⟨j, P, rfl, rfl⟩ l₀
  rw [← wp_level_cg hio hl P b p₁ q₁ (by rw [hp₁, hP, hg']) (by rw [hq₁, b₁]),
    ← wp_level_cg hio' hl (w.io j P) (w.io j b) p₁' q₁'
      (by rw [hp₁']; exact (h.eq_iff hio hio' G).1 (by rw [hP, hg'])) (by rw [hq₁', b₂]), w.wp]
end Tower
section MatchTower
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}
def SameMatch (mt : Match N N' n) (w : TowerIso N N' n) : Prop :=
  ∀ j p p', mt.r ((n ^ j) ^ 2) p p' ↔ N'.QEq (w.io j p) p'
end MatchTower
section Sum
variable {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] {N : NumD C} {q : QuadraticMap ℤ N.X ℝ}
end Sum
section Hom
variable {O : Type} [CommRing O] {N N' : NumD O} (I : NumD.Hom (RingHom.id O) N N')
def gMap : N.Gt →* N'.Gt :=
  have H := NumD.hom_transport O O _ N N' I
  MonoidHom.mk' (fun g => (H.1 g).choose) fun g h =>
    (H.1 _).unique (H.1 _).choose_spec.1 (H.2.1 _ _ _ _ (H.1 g).choose_spec.1 (H.1 h).choose_spec.1)
theorem rel_iff {g : N.Gt} {g' : N'.Gt} : I.Rel g g' ↔ g' = gMap I g :=
  have H := (NumD.hom_transport O O _ N N' I).1 g
  ⟨fun h => H.unique h H.choose_spec.1, fun h => h ▸ H.choose_spec.1⟩
theorem gMap_io (y : N.X) : gMap I (N.io y) = N'.io (I.e y) :=
  ((rel_iff I).1 ((NumD.hom_transport O O _ N N' I).2.2.1 y)).symm
def qMap (k : ℕ) : N.QT k →* N'.QT k :=
  MonoidHom.mk' (fun p => ⟨(Multiplicative.ofAdd (I.e p.1.1.toAdd), gMap I p.1.2), by
    rw [NumD.mem_QT, ← map_pow, N.mem_QT.1 p.2]; exact gMap_io I _⟩)
    fun p q => Subtype.ext (Prod.ext (map_add I.e _ _) (map_mul (gMap I) _ _))
end Hom
section Move
variable {C : Type} [NormedField C] {N N' M M' : NumD C} {n : ℕ} (I : NumD.Hom (RingHom.id C) N M)
  (I' : NumD.Hom (RingHom.id C) N' M')
end Move
end GlobalTheory.SeriesCompare
end


