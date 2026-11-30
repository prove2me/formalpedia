-- Prove2me | Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
-- name    : Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:52:15.751231+00:00
-- url     : https://prove2.me/theorems/0952bf51-9ea5-5458-907a-3cb5f066672a
-- title:
--   Norm Nat Cast Padic Alg Cl Of Coprime
-- statement:
--   Definitions and structural lemmas for Norm Nat Cast Padic Alg Cl Of Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_02.hex_0a.Thm_GlobalTheory_orthogonal_free_of_perfect_alt_zmod
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.ZH
open Classical
section Form
variable {g n : ℕ}
theorem eStd_add_left (a a' b : Fin g ⊕ Fin g → ZMod n) : eStd g n (a + a') b = eStd g n a b + eStd g n a' b := by
  simp only [eStd, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem eStd_add_right (a b b' : Fin g ⊕ Fin g → ZMod n) : eStd g n a (b + b') = eStd g n a b + eStd g n a b' := by
  simp only [eStd, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem eStd_swap (a b : Fin g ⊕ Fin g → ZMod n) : eStd g n b a = -eStd g n a b := by
  simp only [eStd, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
@[simp] theorem eStd_self (a : Fin g ⊕ Fin g → ZMod n) : eStd g n a a = 0 :=
  Finset.sum_eq_zero fun i _ => by ring
@[simp] theorem eStd_zero_left (b : Fin g ⊕ Fin g → ZMod n) : eStd g n 0 b = 0 := by simp [eStd]
@[simp] theorem eStd_zero_right (a : Fin g ⊕ Fin g → ZMod n) : eStd g n a 0 = 0 := by simp [eStd]
def eStdBilin (g n : ℕ) : LinearMap.BilinForm (ZMod n) (Fin g ⊕ Fin g → ZMod n) :=
  LinearMap.mk₂ (ZMod n) (eStd g n) eStd_add_left
    (fun c a b => by
      simp only [eStd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    eStd_add_right
    (fun c a b => by
      simp only [eStd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
@[simp] theorem eStdBilin_apply (a b : Fin g ⊕ Fin g → ZMod n) : eStdBilin g n a b = eStd g n a b := rfl
theorem eStd_single_inr (a : Fin g ⊕ Fin g → ZMod n) (i : Fin g) :
    eStd g n a (Pi.single (.inr i) 1) = a (.inl i) := by
  simp [eStd, Pi.single_apply]
theorem eStd_single_inl (a : Fin g ⊕ Fin g → ZMod n) (i : Fin g) :
    eStd g n a (Pi.single (.inl i) 1) = -a (.inr i) := by
  simp [eStd, Pi.single_apply]
theorem eq_zero_of_eStd_eq_zero {a : Fin g ⊕ Fin g → ZMod n} (h : ∀ b, eStd g n a b = 0) : a = 0 := by
  funext k
  rcases k with i | i
  · exact (eStd_single_inr a i).symm.trans (h _)
  · exact neg_eq_zero.1 ((eStd_single_inl a i).symm.trans (h _))
theorem eStdBilin_bijective : Function.Bijective (eStdBilin g n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a h => eq_zero_of_eStd_eq_zero fun b => LinearMap.congr_fun h b,
    fun f => ⟨Sum.elim (fun i => f (Pi.single (.inr i) 1)) (fun i => -f (Pi.single (.inl i) 1)), ?_⟩⟩
  refine (Pi.basisFun (ZMod n) _).ext fun k => ?_
  rcases k with i | i
  · simp [eStd_single_inl]
  · simp [eStd_single_inr]
theorem nsmul_eq_zero_iff_castHom {r N : ℕ} [NeZero (r * N)] (a : ZMod (r * N)) :
    r • a = 0 ↔ ZMod.castHom (dvd_mul_left N r) (ZMod N) a = 0 := by
  have hr : r ≠ 0 := left_ne_zero_of_mul (NeZero.ne (r * N))
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff,
    Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr)]
end Form
namespace ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
instance instNeZeroExponent : NeZero S.N := ⟨by have := S.N_ge; omega⟩
instance instNeZeroLevel : NeZero (S.r * S.N) :=
  ⟨Nat.mul_ne_zero (by have := S.r_pos; omega) (NeZero.ne S.N)⟩
instance instNeZeroLevelSq : NeZero ((S.r * S.N) ^ 2) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
variable {S}
theorem mem_perp' {H : AddSubgroup S.Gam} {a : S.Gam} : a ∈ S.perp H ↔ ∀ h ∈ H, eStd S.g _ h a = 0 :=
  forall₂_congr fun h _ => by rw [eStd_swap a h, neg_eq_zero]
theorem le_perp_comm {H H' : AddSubgroup S.Gam} : H ≤ S.perp H' ↔ H' ≤ S.perp H :=
  ⟨fun h _ hx => mem_perp'.2 fun _ ha => h ha _ hx, fun h _ hx => mem_perp'.2 fun _ ha => h ha _ hx⟩
theorem le_perp_perp (H : AddSubgroup S.Gam) : H ≤ S.perp (S.perp H) := le_perp_comm.1 le_rfl
variable (S)
@[simp] theorem perp_bot : S.perp ⊥ = ⊤ := top_unique (le_perp_comm.1 bot_le)
@[simp] theorem perp_top : S.perp ⊤ = ⊥ :=
  bot_unique fun _ ha => eq_zero_of_eStd_eq_zero fun b => ha b trivial
@[simp] theorem perp_perp (H : AddSubgroup S.Gam) : S.perp (S.perp H) = H := by
  have h := (GlobalTheory.orthogonal_free_of_perfect_alt_zmod S.N S.r S.Gam (eStdBilin _ _) eStd_self
    eStdBilin_bijective).1 (AddSubgroup.toZModSubmodule _ H)
  refine le_antisymm (fun a ha => ?_) (le_perp_perp H)
  have h1 : a ∈ (eStdBilin S.g _).orthogonal ((eStdBilin S.g _).orthogonal (AddSubgroup.toZModSubmodule _ H)) :=
    fun b hb => mem_perp'.1 ha b (mem_perp'.2 hb)
  rwa [h] at h1
theorem bot_isoFree : S.IsoFree ⊥ := ⟨bot_le, 0, ⟨AddEquiv.ofUnique⟩⟩
theorem prim_ζN : IsPrimitiveRoot S.ζN S.N :=
  S.prim.pow (Nat.pos_of_ne_zero (NeZero.ne _)) (by ring)
def psi : AddChar (ZMod S.N) o := AddChar.zmodChar S.N S.prim_ζN.pow_eq_one
instance finite_hom (T : AddSubgroup S.Gam) : Finite (T →+ ZMod S.N) := DFunLike.finite _
@[simp] theorem ρ_zero : S.ρ 0 = 1 := S.ρ_one 0 (smul_zero _)
theorem proj_eq_one_of_eq_bot {T : AddSubgroup S.Gam} (h : T = ⊥) (c : T →+ ZMod S.N) : S.proj T c = 1 := by
  subst h
  rw [proj, finsum_unique, AddSubgroup.card_bot, Subsingleton.elim (default : (⊥ : AddSubgroup S.Gam)) 0]
  simp
variable {S}
variable (S)
theorem FF_mem (T : AddSubgroup S.Gam) (c : T →+ ZMod S.N) (k : S.J × (T → ZMod ((S.r * S.N) ^ 2))) :
    S.FF T c k ∈ S.R := by
  have := Fintype.ofFinite T
  rw [FF, finsum_eq_sum_of_fintype]
  exact sum_mem fun t _ => mul_mem (S.R.algebraMap_mem _)
    (sum_mem fun j _ => mul_mem (S.R.algebraMap_mem _) (S.ev_mem _ _))
theorem FF_eq_of_eq_bot {T : AddSubgroup S.Gam} (h : T = ⊥) (c : T →+ ZMod S.N)
    (k : S.J × (T → ZMod ((S.r * S.N) ^ 2))) : S.FF T c k = algebraMap o Ω (S.ζ ^ (k.2 0).val) * S.ev 0 k.1 := by
  rw [FF, S.proj_eq_one_of_eq_bot h]
  subst h
  rw [finsum_unique, Subsingleton.elim (default : (⊥ : AddSubgroup S.Gam)) 0]
  simp [Matrix.one_apply]
namespace Test
variable {S} {p : ℕ} [Fact p.Prime] {y : S.R →+* PadicAlgCl p} (τ : S.Test p y)
@[simp] theorem wt_nsmul (v : τ.X) : τ.wt (S.N • v) = 0 := by
  ext t
  rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddMonoidHom.zero_apply]
end Test
variable (M : RatModel o Ω)
@[simp] theorem perp_TT (z : M.Z) : S.perp (S.TT M z) = S.HH M z := S.perp_perp _
end ThetaSys
instance : ArithBase ℤ ℚ := ⟨inferInstance, inferInstance, inferInstance, IsFractionRing.injective ℤ ℚ⟩
namespace ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
def Test.good {p : ℕ} [Fact p.Prime] (y : S.R →+* PadicAlgCl p) (δ : ℝ)
    (hmax : IsGreatest (Set.range fun x => ‖y ⟨S.th x, S.th_mem x⟩‖) δ) (hpos : 0 < δ)
    (hsupp : AddSubgroup.closure {x | ‖y ⟨S.th x, S.th_mem x⟩‖ = δ} = ⊤)
    (hev : ∀ h, IsGreatest (Set.range fun i => ‖y ⟨S.ev h i, S.ev_mem h i⟩‖) δ) : S.Test p y :=
  have hT : S.perp (0 : S.Gam →+ PUnit ⧸ (nsmulAddMonoidHom (S.r * S.N) : PUnit →+ PUnit).range).ker = ⊥ := by
    rw [AddMonoidHom.ker_zero, perp_top]
  have hs : ∀ c h i, ∑ j, y (algebraMap o S.R (S.proj _ c j i)) * y ⟨S.ev h j, S.ev_mem h j⟩ =
      y ⟨S.ev h i, S.ev_mem h i⟩ := fun c h i => by
    rw [S.proj_eq_one_of_eq_bot hT]
    simp [Matrix.one_apply, apply_ite]
  { X := PUnit
    q := 0
    pos := by
      rw [Filter.cofinite_eq_bot]
      exact Filter.tendsto_bot
    yy := 0
    yy_onto := fun a => ⟨0, by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
      rfl⟩
    isoFree := hT ▸ S.bot_isoFree
    wt := 0
    wt_eq := fun x α _ t => by
      rw [(AddSubgroup.mem_bot.1 (hT.le t.2) : (t : S.Gam) = 0), eStd_zero_left]
      exact (map_zero _).symm
    δ := δ
    δ_max := hmax
    δ_pos := hpos
    supp := hsupp.trans AddMonoidHom.ker_zero.symm
    tx := fun x _ => ⟨0, rfl, by simpa using hmax.2 ⟨x, rfl⟩⟩
    le := fun α _ h _ i => by
      rw [hs]
      simpa using (hev h).2 ⟨i, rfl⟩
    eq := fun α _ => by
      obtain ⟨i, hi⟩ := (hev 0).1
      refine ⟨(i, 0), S.FF_mem _ _ _, ?_⟩
      simp only [S.FF_eq_of_eq_bot hT]
      simpa using hi
    unit0 := fun h _ => by
      obtain ⟨i, hi⟩ := (hev h).1
      exact ⟨i, by rw [hs]; exact hi⟩ }
def Test.ofNormOne {p : ℕ} [Fact p.Prime] (y : S.R →+* PadicAlgCl p) (hth : ∀ x, ‖y ⟨S.th x, S.th_mem x⟩‖ = 1)
    (hev : ∀ x i, ‖y ⟨S.ev x i, S.ev_mem x i⟩‖ = 1) : S.Test p y :=
  Test.good S y 1 (by simp [hth]) one_pos (by simp [hth]) fun h => by simp [hev]
end ThetaSys
section Dedekind
variable (o Ω : Type) [CommRing o] [IsDedekindDomain o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable {o Ω}
end Dedekind
section Heisenberg
variable {o : Type} [CommRing o] {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) o)
def heisMat (h u v : ZMod N) : Matrix (ZMod N) (ZMod N) o :=
  Matrix.of fun i j => if j = i + u then ψ (v * (i + h * u)) else 0
theorem heisMat_mul {h : ZMod N} (hh : 2 * h = 1) (u v u' v' : ZMod N) :
    heisMat ψ h u v * heisMat ψ h u' v' = ψ (h * (u * v' - v * u')) • heisMat ψ h (u + u') (v + v') := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + u) (fun j _ hj => by simp [heisMat, hj]) (by simp)]
  simp only [heisMat, Matrix.of_apply, if_true, Matrix.smul_apply, smul_eq_mul, add_assoc]
  split_ifs
  · rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    linear_combination (-(u * v')) * hh
  · simp
omit [NeZero N] in

theorem heisMat_zero_apply (h v i j : ZMod N) : heisMat ψ h 0 v i j = if j = i then ψ (v * i) else 0 := by
  simp [heisMat]
end Heisenberg
section Inhabitants
variable {o : Type} (Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable (o) in

theorem exists_eq_div_bot (x : Ω) : ∃ a ∈ (⊥ : Subalgebra o Ω), ∃ b ∈ (⊥ : Subalgebra o Ω), x = a / b := by
  obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective o x
  exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h.symm⟩
variable {r N : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) {ζ : o} (hζ : IsPrimitiveRoot ζ ((r * N) ^ 2))
  (hu : IsUnit ((r * N : ℕ) : o))
def pointSys : ThetaSys o Ω where
  g := 0
  N := N
  r := r
  N_ge := hN
  r_pos := hr
  ζ := ζ
  prim := hζ
  unit := hu
  J := Unit
  ρ _ := 1
  ρ_one _ _ := by convert rfl
  ρ_mul _ _ := ⟨0, by simp⟩
  ρ_add _ _ _ := by simp
  th _ := 1
  ev _ _ := 1
  R := ⊥
  fg := Subalgebra.fg_bot
  frac := exists_eq_div_bot o Ω
  th_mem _ := one_mem _
  ev_mem _ _ := one_mem _
  supp := by simp
  th_ne := ⟨0, one_ne_zero⟩
variable (hodd : Odd N) (ϖ : o) (hϖ : ϖ ≠ 0)
def heisSys : ThetaSys o Ω :=
  haveI : NeZero N := ⟨by omega⟩
  haveI : NeZero (r * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h1 : (ζ ^ (r ^ 2 * N)) ^ N = 1 := by
    rw [← pow_mul, ← hζ.pow_eq_one]
    congr 1
    ring
  have hh : 2 * ((N / 2 + 1 : ℕ) : ZMod N) = 1 := by
    have : ((2 * (N / 2 + 1) : ℕ) : ZMod N) = ((N + 1 : ℕ) : ZMod N) := by
      congr 1
      have := Nat.odd_iff.1 hodd
      omega
    simpa using this
  { g := 1
    N := N
    r := r
    N_ge := hN
    r_pos := hr
    ζ := ζ
    prim := hζ
    unit := hu
    J := ZMod N
    ρ := fun a => heisMat (AddChar.zmodChar N h1) (N / 2 + 1 : ℕ)
      (ZMod.castHom (dvd_mul_left N r) (ZMod N) (a (.inl 0))) (ZMod.castHom (dvd_mul_left N r) (ZMod N) (a (.inr 0)))
    ρ_one := fun a ha => by
      rw [(nsmul_eq_zero_iff_castHom _).1 (congrFun ha (.inl 0)), (nsmul_eq_zero_iff_castHom _).1 (congrFun ha (.inr 0))]
      ext i j
      simp [heisMat_zero_apply, Matrix.one_apply, eq_comm]
    ρ_mul := fun a b => ⟨_, by
      rw [heisMat_mul _ hh, AddChar.zmodChar_apply, ← pow_mul, Pi.add_apply, Pi.add_apply, map_add, map_add]⟩
    ρ_add := fun a b h => by
      have h2 := (nsmul_eq_zero_iff_castHom _).1 h
      rw [eStd, Fin.sum_univ_one, map_sub, map_mul, map_mul] at h2
      rw [heisMat_mul _ hh, h2, mul_zero, AddChar.map_zero_eq_one, one_smul, Pi.add_apply, Pi.add_apply, map_add,
        map_add]
    th := fun x => algebraMap o Ω (ϖ ^ (x (.inl 0)).valMinAbs.natAbs ^ 2)
    ev := fun _ j => algebraMap o Ω (ϖ ^ (r ^ 2 * N * j.valMinAbs.natAbs ^ 2))
    R := ⊥
    fg := Subalgebra.fg_bot
    frac := exists_eq_div_bot o Ω
    th_mem := fun _ => ⟨_, rfl⟩
    ev_mem := fun _ _ => ⟨_, rfl⟩
    supp := by
      have h : algebraMap o Ω ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective o Ω)).2 hϖ
      simp [h]
    th_ne := ⟨0, by simp⟩ }
section HeisTests
variable {p : ℕ} [Fact p.Prime] (y : (heisSys Ω hN hr hζ hu hodd ϖ hϖ).R →+* PadicAlgCl p)
local notation "𝐒" => heisSys Ω hN hr hζ hu hodd ϖ hϖ
theorem norm_th_heisSys (x : (𝐒).Gam) :
    ‖y ⟨(𝐒).th x, (𝐒).th_mem x⟩‖ = ‖y (algebraMap o _ ϖ)‖ ^ (x (.inl (0 : Fin 1))).valMinAbs.natAbs ^ 2 := by
  rw [← norm_pow, ← map_pow, ← map_pow]
  rfl
theorem norm_ev_heisSys (x : (𝐒).Gam) (j : ZMod N) :
    ‖y ⟨(𝐒).ev x j, (𝐒).ev_mem x j⟩‖ = ‖y (algebraMap o _ ϖ)‖ ^ (r ^ 2 * N * j.valMinAbs.natAbs ^ 2) := by
  rw [← norm_pow, ← map_pow, ← map_pow]
  rfl
def heisTestGood (h : ‖y (algebraMap o _ ϖ)‖ = 1) : (𝐒).Test p y :=
  ThetaSys.Test.ofNormOne _ y (fun x => by rw [norm_th_heisSys, h, one_pow])
    fun x i => (norm_ev_heisSys Ω hN hr hζ hu hodd ϖ hϖ y x i).trans (by rw [h, one_pow])
end HeisTests
end Inhabitants
section Away
open NumberField
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
abbrev AwayBase : Type := Localization.Away (n : 𝓞 K)
namespace AwayBase
variable [NeZero n]
theorem powers_le : Submonoid.powers (n : 𝓞 K) ≤ nonZeroDivisors _ :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.2 (NeZero.ne n))
theorem injective : Function.Injective (algebraMap (𝓞 K) (AwayBase K n)) :=
  IsLocalization.injective _ (powers_le K n)
instance instIsDomain : IsDomain (AwayBase K n) := IsLocalization.isDomain_localization (powers_le K n)
instance instIsDedekindDomain : IsDedekindDomain (AwayBase K n) :=
  IsLocalization.isDedekindDomain _ (powers_le K n) _
instance instCharZero : CharZero (AwayBase K n) := charZero_of_injective_algebraMap (injective K n)
omit [NeZero n] in

theorem finiteType : Algebra.FiniteType ℤ (AwayBase K n) :=
  Algebra.FiniteType.trans (S := 𝓞 K) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (n : 𝓞 K)) (AwayBase K n))
instance instArithBase : ArithBase (AwayBase K n) (FractionRing (AwayBase K n)) :=
  ⟨inferInstance, by convert finiteType K n using 1 <;> first | rfl | exact Subsingleton.elim _ _, inferInstance,
    IsFractionRing.injective _ _⟩
end AwayBase
end Away
example : eStd 1 3 (Pi.single (.inl 0) 1) (Pi.single (.inr 0) 1) = 1 := by simp [eStd]
example : eStd 1 3 (Pi.single (.inr 0) 1) (Pi.single (.inl 0) 1) = -1 := by simp [eStd]
end GlobalTheory.ZH
end


