-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_window_budget
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:35:37.982272+00:00
-- url     : https://prove2.me/submissions/39ee3de2-e4e2-4f9d-bee3-75d3e0c36281

import Definitions.hex_5b.hex_cd.Def_DynApproxIdx_Main_NativeFallbackWindowBudget
import Theorems.hex_61.hex_c2.Thm_DynApproxIdx_Main_native_fallback_window_capacity

open DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackWindowCapacity
open DynApproxIdx.Main.NativeFallbackImage (growth editCost queryCost nameBound spliceBound depthBound)
open DynApproxIdx.Main.NativeRejectedHardQuery (gateTime commitTime)
open DynApproxIdx.Main.FixedScaleDispatch (overhead)

private def factor (dispatch gate commit a b c : ℕ) :=
  max dispatch (max (gate+a*644543+1+commit) (gate+b*33+c*282+136+commit)) + 1610191

private theorem account (dispatch gate commit a b c s M N J r p d : ℕ)
    (hs : 2 ≤ s) (hJ : 1 ≤ J) (hM : M ≤ 5*s) (hN : N ≤ 4*s)
    (hr : r ≤ 18*J) (hp : p ≤ 6*J) (hd : d ≤ 12*J) :
    let E := 1120*r^2 + 13 + 1100*p^2 + 18
    let edit := gate + (a*(1800*r^2+30+(4*d+30)+35+1700*p^2)+1+commit)
    let query := gate + (b*(4*M+13)+c*((4*d+8)*M+2)+136) + commit
    let C := max dispatch (max edit query)
    let D := factor dispatch gate commit a b c
    edit ≤ D*J^2 ∧ 129 + N*E + 2*M + 8 + C ≤ D*s*J^2 := by
  intro E edit query C D
  have pos : 1 ≤ J^2 := Nat.one_le_pow _ _ hJ
  have lin : J ≤ J^2 := Nat.le_self_pow (by decide) _
  have nSq := Nat.pow_le_pow_left hr 2
  have pSq := Nat.pow_le_pow_left hp 2
  have growthBound : E ≤ 402511*J^2 := by
    unfold E
    linarith only [pos, nSq, pSq]
  have work : 1800*r^2+30+(4*d+30)+35+1700*p^2 ≤ 644543*J^2 := by
    linarith only [pos, lin, nSq, pSq, hd]
  have scaled := fun (t : ℕ) => Nat.le_mul_of_pos_right t pos
  have editBound : edit ≤ (gate+a*644543+1+commit)*J^2 := by
    unfold edit
    linarith only [scaled gate, scaled commit, pos, Nat.mul_le_mul_left a work]
  have sBound : s ≤ s*J^2 := scaled s
  have area : 1 ≤ s*J^2 := by omega
  have ingress : 4*M+13 ≤ 33*(s*J^2) := by omega
  have snapshot : (4*d+8)*M+2 ≤ 282*(s*J^2) := by
    have h : 4*d+8 ≤ 56*J^2 := by omega
    linarith only [Nat.mul_le_mul h hM, area]
  have scaledArea := fun (t : ℕ) => Nat.le_mul_of_pos_right t area
  have queryBound : query ≤ (gate+b*33+c*282+136+commit)*(s*J^2) := by
    unfold query
    linarith only [scaledArea gate, scaledArea commit, area, Nat.mul_le_mul_left b ingress,
      Nat.mul_le_mul_left c snapshot]
  let P := max dispatch (max (gate+a*644543+1+commit) (gate+b*33+c*282+136+commit))
  have eP : gate+a*644543+1+commit ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have peakBound : C ≤ P*(s*J^2) := by
    refine max_le ((scaledArea dispatch).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (max_le (editBound.trans (Nat.mul_le_mul eP (Nat.le_mul_of_pos_left _ (by omega))))
        (queryBound.trans (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))))
  change edit ≤ (P+1610191)*J^2 ∧ _ ≤ (P+1610191)*s*J^2
  refine ⟨editBound.trans (Nat.mul_le_mul_right _ (eP.trans (Nat.le_add_right _ _))), ?_⟩
  linarith only [Nat.mul_le_mul hN growthBound, hM, sBound, area, peakBound]

private def rawConstant := factor overhead gateTime commitTime
  (NativeRunRejectedEdit.program.emit.size+2)
  ((NativeFallbackQueryInput.program NativeFallbackEditFrame.base).emit.size+2)
  (NativeRawSnapshot.program.emit.size+2)

private theorem rawBound (s sc M N : ℕ) (h : Room s sc M N) :
    (editCost (arena s) M : ℝ) ≤ (rawConstant : ℝ)*(Real.logb 2 s)^2 ∧
    ((129+N*perEdit s M+2*M+8+peak s M : ℕ) : ℝ) ≤
      (rawConstant : ℝ)*s*(Real.logb 2 s)^2 := by
  let J := Nat.log 2 s
  have hJ : 1 ≤ J := Nat.log_pos (by decide) h.scale
  have names : nameBound (arena s) ≤ 18*J := h.nameLog.trans (by unfold J at *; omega)
  have splice : spliceBound M ≤ 6*J := h.spliceLog.trans (by unfold J at *; omega)
  have depth : depthBound M ≤ 12*J := by
    have mono : Nat.log 2 (M+1) ≤ Nat.log 2 (M+2) := Nat.log_mono_right (by omega)
    unfold depthBound
    unfold spliceBound at splice
    omega
  have natBounds : editCost (arena s) M ≤ rawConstant*J^2 ∧
      129+N*perEdit s M+2*M+8+peak s M ≤ rawConstant*s*J^2 :=
    account overhead gateTime commitTime (NativeRunRejectedEdit.program.emit.size+2)
      ((NativeFallbackQueryInput.program NativeFallbackEditFrame.base).emit.size+2)
      (NativeRawSnapshot.program.emit.size+2) s M N J _ _ _ h.scale hJ h.bound h.count names splice depth
  have logLe : (J : ℝ) ≤ Real.logb 2 s := by simpa [J] using Real.natLog_le_logb s 2
  have sqLe := pow_le_pow_left₀ (Nat.cast_nonneg J) logLe 2
  constructor
  · refine (Nat.cast_le.mpr natBounds.1).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left sqLe (by positivity)
  · refine (Nat.cast_le.mpr natBounds.2).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left sqLe (by positivity)

private theorem lookup (c : ℝ) (k s : ℕ) (hc : 1 ≤ c) (hk : 1 ≤ k) (pow : 2^k ≤ s) :
    1 ≤ Real.logb 2 s ∧ 1 ≤ c^k * Real.logb 2 s ^ k / (k.factorial : ℝ) := by
  have hp : (2 : ℝ)^k ≤ s := by exact_mod_cast pow
  have logLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
  have hkl : (k : ℝ) ≤ Real.logb 2 s := by simpa [Real.logb_pow] using logLe
  refine ⟨(show (1:ℝ) ≤ k by exact_mod_cast hk).trans hkl,
    (le_div_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mpr ?_⟩
  rw [one_mul]
  calc
    (k.factorial : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ Real.logb 2 s ^ k := pow_le_pow_left₀ (by positivity) hkl k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc)

theorem solution : NativeFallbackWindowBudget.Spec := by
  have pos : 0 < (rawConstant : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold rawConstant factor
    exact Nat.add_pos_right _ (by decide)
  refine ⟨rawConstant, pos, ?_⟩
  intro k s σ hk seq M L N E C
  obtain ⟨edit, cells⟩ := rawBound s _ M N (native_fallback_window_capacity k s σ hk seq)
  refine ⟨edit, cells, ?_⟩
  intro c e K X hc he F space
  obtain ⟨logLo, lookupLo⟩ := lookup c k s hc hk seq.2.1
  have extra : (rawConstant:ℝ)*s*L^2 ≤ (rawConstant:ℝ)*s*F*L^e := by
    exact mul_le_mul
      (le_mul_of_one_le_right (by positivity) lookupLo)
      (pow_le_pow_right₀ logLo he)
      (sq_nonneg _)
      (mul_nonneg (by positivity) (le_trans zero_le_one lookupLo))
  have sum : 129+X+N*E+2*M+8+C = X+(129+N*E+2*M+8+C) := by omega
  rw [sum, Nat.cast_add]
  exact (add_le_add space (cells.trans extra)).trans_eq (by ring)
