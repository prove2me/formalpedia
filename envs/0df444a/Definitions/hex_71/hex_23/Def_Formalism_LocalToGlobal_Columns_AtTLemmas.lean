-- Prove2me | Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
-- name    : Formalism_LocalToGlobal_Columns_AtTLemmas
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:53:04.791715+00:00
-- url     : https://prove2.me/theorems/7123f8a7-351f-55b0-bd75-a7f8af6cfae4
-- title:
--   At TLemmas
-- statement:
--   Definitions and structural lemmas for At TLemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2c.hex_f0.Thm_Formalism_L2_Col_DecoSet_dia_mul
import Theorems.hex_3d.hex_fc.Thm_Formalism_L2_Col_DecoSet_dia_one
import Theorems.hex_e6.hex_79.Thm_Formalism_L2_Col_DecoSet_dia_smul
import Theorems.hex_5a.hex_72.Thm_Formalism_L2_Col_DecoSet_upSet_finite
import Theorems.hex_54.hex_25.Thm_Formalism_L2_Col_LocOp_ofMap_op_apply
import Theorems.hex_d2.hex_fa.Thm_Formalism_L2_Col_LocOp_ofNbr_op_apply
import Theorems.hex_29.hex_d7.Thm_Formalism_L2_Col_inv_smul_mem
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section DiaMoves
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem upA_smul {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {x : Sp E n} (hx : x ∈ N)
    {r : 𝓞 E} (hr : r ∉ P.asIdeal) : upA P.asIdeal N (r • x) = upA P.asIdeal N x := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have e : a • (r • x) = (r • a) • x := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
      ring
    rw [SetLike.mem_coe, e]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨r • a, Submodule.smul_mem _ r ha, rfl⟩)
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨s, p, hp, e⟩ := P.isMaximal.exists_inv hr
    have e2 : a • x = a • (p • x) + (s • a) • (r • x) := by
      have e3 : (s • a) • (r • x) = a • ((s * r) • x) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
        ring
      rw [e3, ← smul_add, ← add_smul, add_comm, e, one_smul]
    rw [SetLike.mem_coe, e2]
    exact Submodule.add_mem_sup (inv_smul_mem ha (Submodule.smul_mem_smul hp hx))
      (Submodule.subset_span ⟨s • a, Submodule.smul_mem _ s ha, rfl⟩)
theorem exists_lift_unit (P : HeightOneSpectrum (𝓞 E)) (c : (𝓞 E ⧸ P.asIdeal)ˣ) :
    ∃ r : 𝓞 E, Ideal.Quotient.mk P.asIdeal r = c.1 ∧ r ∉ P.asIdeal := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective c.1
  refine ⟨r, hr, fun h0 => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, hr] at h0
  exact c.ne_zero h0
theorem Deco.IsUp.dia {P : ST} {q : 𝓞 E} {d d' : Deco E n ST SG} (hd : d.Ok) (h : Deco.IsUp P q d d')
    (c : DiaG E ST) : Deco.IsUp P q (d.dia c) (d'.dia c) := by
  classical
  obtain ⟨x, hx, hfx, rfl⟩ := h
  obtain ⟨r, hr, hrP⟩ := exists_lift_unit P.1 (c P)⁻¹
  have hN : upN P.1.asIdeal d.N (r • x) = upN P.1.asIdeal d.N x := by
    unfold upN
    rw [upA_smul hx hrP]
  refine ⟨r • x, Submodule.smul_mem _ r hx, ?_, ?_⟩
  · show (c P).1 * d.f P (r • x) = 1
    rw [hd.f_smul P r x (le_locP _ _ hx), hr, hfx, mul_one, Units.mul_inv]
  · ext1
    · exact hN.symm
    · funext Q y
      simp only [Deco.dia, Deco.up]
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self, Function.update_self]
        have hiff : y ∈ localization₂ Q.1.asIdeal (upN Q.1.asIdeal d.N (r • x)) ↔
            y ∈ localization₂ Q.1.asIdeal (upN Q.1.asIdeal d.N x) := by rw [hN]
        by_cases hy : y ∈ localization₂ Q.1.asIdeal (upN Q.1.asIdeal d.N x)
        · rw [if_pos hy]
          exact (if_pos (hiff.2 hy)).symm
        · rw [if_neg hy, mul_zero]
          exact (if_neg (fun h' => hy (hiff.1 h'))).symm
      · rw [Function.update_of_ne hQ, Function.update_of_ne hQ]
    · rfl
theorem Deco.kerAt_dia (d : Deco E n ST SG) (c : DiaG E ST) (P : ST) : (d.dia c).kerAt P = d.kerAt P := by
  unfold Deco.kerAt
  congr 1
  ext x
  show (x ∈ d.N ∧ (c P).1 * d.f P x = 0) ↔ (x ∈ d.N ∧ d.f P x = 0)
  rw [Units.mul_right_eq_zero]
theorem Deco.IsDnA.dia {P : ST} {q : 𝓞 E} {a : 𝓞 E ⧸ P.1.asIdeal} {d d' : Deco E n ST SG} (hd : d.Ok)
    (hd' : d'.Ok) (h : Deco.IsDnA P q a d d') (c : DiaG E ST) : Deco.IsDnA P q a (d.dia c) (d'.dia c) := by
  classical
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · ext1
    · show d'.N = (d.dia c).dnN P
      unfold Deco.dnN
      rw [Deco.kerAt_dia]
      exact congrArg Deco.N h1
    · funext Q y
      have h3 : d'.f Q = (d.dn P (d'.f P)).f Q := by rw [← h1]
      simp only [Deco.dia, Deco.dn] at h3 ⊢
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
      · rw [Function.update_of_ne hQ]
        rw [Function.update_of_ne hQ] at h3
        rw [h3]
    · have h6 := congrArg Deco.be h1
      exact h6
  · intro e he hfe
    obtain ⟨r, hr, hrP⟩ := exists_lift_unit P.1 (c P)
    have hfe' : (c P).1 * d.f P e = 1 := hfe
    have h4 : d.f P (r • e) = 1 := by rw [hd.f_smul P r e (le_locP _ _ he), hr, hfe']
    have h5 := h2 (r • e) (Submodule.smul_mem _ r he) h4
    show (c P).1 * d'.f P (q • e) = a
    rw [smul_comm] at h5
    by_cases hy : q • e ∈ d'.at P.1
    · rw [← h5, hd'.f_smul P r _ hy, hr]
    · have hy' : r • q • e ∉ d'.at P.1 := by
        intro hm
        apply hy
        obtain ⟨s, hs, hm'⟩ := (mem_locP P.1 _ _).1 hm
        refine (mem_locP P.1 _ _).2 ⟨s * r, fun hsr => ?_, by rw [mul_smul]; exact hm'⟩
        rcases P.1.isPrime.mem_or_mem hsr with h' | h'
        · exact hs h'
        · exact hrP h'
      rw [← h5, hd'.f_off P _ hy, hd'.f_off P _ hy', mul_zero]
instance diaAction : MulAction (DiaG E ST) (DecoSet E n ST SG) where
  smul c d := d.dia c
  one_smul := DecoSet.dia_one
  mul_smul c c' d := DecoSet.dia_mul c c' d
instance diaComm : SMulCommClass (DiaG E ST) (UF E n × GLG E n SG) (DecoSet E n ST SG) :=
  ⟨fun c a d => (DecoSet.dia_smul c a d)⟩
theorem DecoSet.dia_inv_dia (c : DiaG E ST) (d : DecoSet E n ST SG) : (d.dia c).dia c⁻¹ = d :=
  inv_smul_smul c d
theorem DecoSet.dia_mem_upSet (c : DiaG E ST) (P : ST) (q : 𝓞 E) (d d' : DecoSet E n ST SG) :
    d'.dia c ∈ (d.dia c).upSet P q ↔ d' ∈ d.upSet P q := by
  constructor
  · intro h
    have h1 : ((d'.dia c).dia c⁻¹) ∈ ((d.dia c).dia c⁻¹).upSet P q := Deco.IsUp.dia (d.dia c).2 h c⁻¹
    rwa [DecoSet.dia_inv_dia, DecoSet.dia_inv_dia] at h1
  · intro h
    exact Deco.IsUp.dia d.2 h c
theorem DecoSet.sum_dia {M : Type*} [AddCommMonoid M] (nb : DecoSet E n ST SG → Finset (DecoSet E n ST SG))
    (c : DiaG E ST) (h : ∀ d d', d'.dia c ∈ nb (d.dia c) ↔ d' ∈ nb d) (F : DecoSet E n ST SG → M)
    (d : DecoSet E n ST SG) : ∑ d' ∈ nb d, F (d'.dia c) = ∑ d' ∈ nb (d.dia c), F d' :=
  Finset.sum_equiv (MulAction.toPerm c) (fun d' => (h d d').symm) (fun _ _ => rfl)
end DiaMoves
section OpsL
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
theorem diaG_apply (c : DiaG X.E ST) (φ : (formGSD C Λ).EqFun) (d : DecoSet X.E n ST SG) :
    ((diaG C Λ c φ : (formGSD C Λ).EqFun) : (formGSD C Λ).D → (formGSD C Λ).V) d =
      (φ : (formGSD C Λ).D → (formGSD C Λ).V) (d.dia c) := by
  unfold diaG
  exact LocOp.ofMap_op_apply (S := formGSD C Λ) (S' := formGSD C Λ) _ _ _ _ _ φ d
theorem UG_apply (P : ST) (q : 𝓞 X.E) (φ : (formGSD C Λ).EqFun) (d : DecoSet X.E n ST SG) :
    ((UG C Λ P q φ : (formGSD C Λ).EqFun) : (formGSD C Λ).D → (formGSD C Λ).V) d =
      ∑ d' ∈ (DecoSet.upSet_finite d P q).toFinset, (φ : (formGSD C Λ).D → (formGSD C Λ).V) d' := by
  unfold UG
  exact LocOp.ofNbr_op_apply (S := formGSD C Λ) (S' := formGSD C Λ) _ _ _ _ _ φ d
theorem diaG_one : diaG C Λ 1 = 1 := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext d
  rw [diaG_apply, DecoSet.dia_one]
  rfl
theorem diaG_mul (c c' : DiaG X.E ST) : diaG C Λ (c * c') = diaG C Λ c * diaG C Λ c' := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext d
  rw [Module.End.mul_apply, diaG_apply, diaG_apply, diaG_apply, mul_comm, DecoSet.dia_mul]
def diaHom : DiaG X.E ST →* Module.End X.K (formGSD C Λ).EqFun where
  toFun := diaG C Λ
  map_one' := diaG_one C Λ
  map_mul' := diaG_mul C Λ
theorem UG_diaG (P : ST) (q : 𝓞 X.E) (c : DiaG X.E ST) :
    UG C Λ P q * diaG C Λ c = diaG C Λ c * UG C Λ P q := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext d
  rw [Module.End.mul_apply, Module.End.mul_apply, UG_apply, diaG_apply, UG_apply]
  refine (Finset.sum_congr rfl fun d' _ => diaG_apply C Λ c φ d').trans ?_
  exact DecoSet.sum_dia (fun d => (DecoSet.upSet_finite d P q).toFinset) c
    (fun d d' => by
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact DecoSet.dia_mem_upSet c P q d d')
    (fun d' => (φ : (formGSD C Λ).D → (formGSD C Λ).V) d') d
theorem comm_NmG {A : Module.End X.K (formGSD C Λ).EqFun} (hA : ∀ c, A * diaG C Λ c = diaG C Λ c * A) (P : ST) :
    A * NmG C Λ P = NmG C Λ P * A := by
  unfold NmG
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => hA _
end OpsL
section ColsL
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
theorem mem_ColRamV (u : Pr.Word) (j : ℕ) (φ : ColV W Ch u j) :
    φ ∈ ColRamV W Ch u j ↔ ∀ P, NmOp W Ch u j P φ = 0 := by
  simp only [ColRamV, Submodule.mem_iInf, LinearMap.mem_ker]
theorem mem_ColRamV_of_comm (u : Pr.Word) (j : ℕ) {A : Module.End X.K (ColV W Ch u j)}
    (hA : ∀ c, A * diaG (colVal W u j (Pr.vT u) Pr.vGs) (colLev Ch j) c =
      diaG (colVal W u j (Pr.vT u) Pr.vGs) (colLev Ch j) c * A)
    {φ : ColV W Ch u j} (hφ : φ ∈ ColRamV W Ch u j) : A φ ∈ ColRamV W Ch u j := by
  rw [mem_ColRamV] at hφ ⊢
  intro P
  have h1 : NmOp W Ch u j P * A = A * NmOp W Ch u j P := (comm_NmG _ _ hA P).symm
  rw [← Module.End.mul_apply, h1, Module.End.mul_apply, hφ P, map_zero]
theorem UOp_mem_ColRamV (u : Pr.Word) (j : ℕ) (P : {P // P ∈ Pr.vT u}) {φ : ColV W Ch u j}
    (hφ : φ ∈ ColRamV W Ch u j) : UOp W Ch u j P φ ∈ ColRamV W Ch u j :=
  mem_ColRamV_of_comm W Ch u j (UG_diaG _ _ P _) hφ
theorem list_prod_mem {M : Type*} [AddCommGroup M] [Module X.K M] (p : Submodule X.K M)
    (l : List (Module.End X.K M)) (h : ∀ A ∈ l, ∀ φ ∈ p, A φ ∈ p) : ∀ φ ∈ p, l.prod φ ∈ p := by
  induction l with
  | nil => intro φ hφ; simpa using hφ
  | cons A l ih =>
    intro φ hφ
    rw [List.prod_cons, Module.End.mul_apply]
    exact h A (List.mem_cons_self) _ (ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) φ hφ)
theorem pow_mem {M : Type*} [AddCommGroup M] [Module X.K M] (p : Submodule X.K M)
    (A : Module.End X.K M) (h : ∀ φ ∈ p, A φ ∈ p) (k : ℕ) : ∀ φ ∈ p, (A ^ k) φ ∈ p := by
  induction k with
  | zero => intro φ hφ; simpa using hφ
  | succ k ih =>
    intro φ hφ
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (h φ hφ)
theorem UprodC_mem_ColRamV (u : Pr.Word) (j : ℕ) (w : HeightOneSpectrum (𝓞 X.K)) {φ : ColV W Ch u j}
    (hφ : φ ∈ ColRamV W Ch u j) : UprodC W Ch u j w φ ∈ ColRamV W Ch u j := by
  refine list_prod_mem (ColRamV W Ch u j) _ ?_ φ hφ
  intro A hA ψ hψ
  obtain ⟨P, -, rfl⟩ := List.mem_map.1 hA
  exact UOp_mem_ColRamV W Ch u j P hψ
theorem TUmC_mem_MramV (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) {φ : MfV W Ch u}
    (hφ : φ ∈ MramV W Ch u) : TUmC W Ch u w φ ∈ MramV W Ch u := by
  unfold TUmC
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _
    (pow_mem (MramV W Ch u) _ (fun ψ hψ => UprodC_mem_ColRamV W Ch u 0 w hψ) R.m φ hφ)
def TUmR (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) : Module.End X.K (MramV W Ch u) :=
  (TUmC W Ch u w).restrict fun _ h => TUmC_mem_MramV W Ch u w h
end ColsL
section SeenL
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (W : Wts X Pr.Word R)
end SeenL
end Formalism.L2.Col


