-- Prove2me | Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
-- name    : LeanNct_Auto_Preliminaries_KKernels
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:21:44.46515+00:00
-- url     : https://prove2.me/theorems/0b0d523c-4415-5333-85fa-38c277228406
-- title:
--   KKernels
-- statement:
--   Definitions and structural lemmas for KKernels, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
abbrev RealVector (d : ℕ) := Fin d → ℝ
abbrev PairVector (d : ℕ) := Fin d → ℝ × ℝ
abbrev KKernel (k : ℕ) := RealVector k × ℝ → ℝ
abbrev CubeKernel (k : ℕ) := RealVector k → ℝ
def coordinateSum {d : ℕ} (x : RealVector d) : ℝ := ∑ i, x i
def aux_cubeDifferenceEquiv (d : ℕ) :
    RealVector d × RealVector d ≃ᵐ RealVector d × RealVector d where
  toFun y := (y.1, y.2 - y.1)
  invFun y := (y.1, y.1 + y.2)
  left_inv y := by
    apply Prod.ext <;> simp
  right_inv y := by
    apply Prod.ext <;> simp
  measurable_toFun := (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_fst.add continuous_snd)).measurable
noncomputable def aux_cubeReorderEquiv (d r : ℕ) :
    RealVector d × (RealVector d × RealVector r) ≃ᵐ
      (RealVector d × RealVector d) × RealVector r :=
  MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))
def concatVector (n k : ℕ) (hk : k ≤ n) (u : RealVector k)
    (v : RealVector (n - k)) : RealVector n :=
  fun i => if hi : i.1 < k then u ⟨i.1, hi⟩ else v ⟨i.1 - k, by omega⟩
noncomputable def aux_concatIndexEquiv (n k : ℕ) (hkn : k ≤ n) :
    Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
noncomputable def aux_concatVectorEquiv (n k : ℕ) (hkn : k ≤ n) :
    (RealVector k × RealVector (n - k)) ≃ᵐ RealVector n :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin (n - k) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ)
      (aux_concatIndexEquiv n k hkn))
def cubeShiftVector (n k : ℕ) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (u : RealVector k) : RealVector n :=
  let _hkn := hkn
  fun i => if hi : i.1 < k then
    if h ⟨i.1, hi⟩ = 0 then 0 else u ⟨i.1, hi⟩
  else 0
def cubeShift (n k : ℕ) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (u : RealVector k) : RealVector n → RealVector n :=
  fun x => x + cubeShiftVector n k hkn h u
def eraseVector {d : ℕ} (i : Fin (d + 1)) (x : RealVector (d + 1)) : RealVector d :=
  fun j => x (i.succAbove j)
def cubeCorner {k : ℕ} (y : RealVector k × RealVector k) (h : Fin k → Fin 2) :
    RealVector k :=
  fun i => if h i = 0 then y.1 i else y.2 i
def prismIndex {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin (n - k + 1)) : Fin n :=
  ⟨k - 1 + i.1, by omega⟩
def prismPoint {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (y : RealVector k × RealVector k)
    (x : RealVector (n - k + 1)) (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    RealVector n :=
  let _hk := hk
  concatVector n k hkn (cubeCorner y h) (eraseVector i x)
def aux_prismFiber {k d : ℕ} (s : ℝ) (a : RealVector k) (t : RealVector d) :
    RealVector (d + 1) :=
  Fin.cons (s - coordinateSum a - coordinateSum t) t
def aux_prismTailMap {k d : ℕ} (i : Fin (d + 1)) (s : ℝ) (a : RealVector k)
    (t : RealVector d) : RealVector d :=
  eraseVector i (aux_prismFiber s a t)
def aux_prismPullback (n k : ℕ) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (i : Fin (n - k + 1)) (u : RealVector k) (s : ℝ) :
    RealVector n → RealVector n := fun z =>
  let z' := (aux_concatVectorEquiv n k hkn).symm z
  concatVector n k hkn (cubeCorner (z'.1, z'.1 + u) h)
    (aux_prismTailMap i s z'.1 z'.2)
def aux_succPrismIndex (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (n - (k + 1) + 1)) : Fin (n - k + 1) :=
  Fin.cast (by omega) i.succ
def aux_newPrismFiber (k d : ℕ) (x : RealVector (d + 1)) :
    RealVector (k + 1 + d - (k + 1) + 1) :=
  fun a => x (Fin.cast (by omega) a)
def aux_oldPrismTail (k d : ℕ) (x : RealVector (d + 1)) :
    RealVector (k + 1 + d - k) :=
  fun a => x (Fin.cast (by omega) a)
noncomputable def aux_prismScalarReorderEquiv (k d : ℕ) :
    RealVector k × (ℝ × RealVector d) ≃ᵐ ℝ × (RealVector k × RealVector d) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc)
noncomputable def aux_fourBlockReorder (k d : ℕ) :
    (RealVector k × (ℝ × RealVector d)) × ℝ ≃ᵐ
      ((RealVector k × ℝ) × ℝ) × RealVector d := by
  let e1 : (RealVector k × (ℝ × RealVector d)) × ℝ ≃ᵐ
      RealVector k × ((ℝ × RealVector d) × ℝ) := MeasurableEquiv.prodAssoc
  let e2a : (ℝ × RealVector d) × ℝ ≃ᵐ ℝ × (RealVector d × ℝ) :=
    MeasurableEquiv.prodAssoc
  let e2b : ℝ × (RealVector d × ℝ) ≃ᵐ ℝ × (ℝ × RealVector d) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm
  let e2c : ℝ × (ℝ × RealVector d) ≃ᵐ (ℝ × ℝ) × RealVector d :=
    MeasurableEquiv.prodAssoc.symm
  let e2 := e2a.trans (e2b.trans e2c)
  let e3 : RealVector k × ((ℝ × ℝ) × RealVector d) ≃ᵐ
      (RealVector k × (ℝ × ℝ)) × RealVector d := MeasurableEquiv.prodAssoc.symm
  let e4 : (RealVector k × (ℝ × ℝ)) × RealVector d ≃ᵐ
      ((RealVector k × ℝ) × ℝ) × RealVector d :=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.refl _)
  exact e1.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e2).trans (e3.trans e4))
noncomputable def aux_prismInnerReorderEquiv (k d : ℕ) :
    RealVector d × (RealVector k × ℝ) ≃ᵐ RealVector k × (ℝ × RealVector d) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodAssoc.trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm)))
noncomputable def aux_prismCoordinateReorderEquiv (k d : ℕ) :
    RealVector k × (ℝ × (RealVector k × RealVector d)) ≃ᵐ
      (RealVector k × RealVector k) × (ℝ × RealVector d) :=
  MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
          (aux_prismInnerReorderEquiv k d)).trans MeasurableEquiv.prodAssoc.symm)))
noncomputable def aux_prismTailSplitEquiv (d : ℕ) (j : Fin (d + 1)) :
    RealVector (d + 1) ≃ᵐ ℝ × RealVector d :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) j
def aux_singlyCancellativeBaseChange (k d : ℕ) :
    (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (d + 1))) →
      ((RealVector k × RealVector k) × RealVector (d + 2)) × ℝ :=
  fun p => ((p.1, Fin.cons p.2.2.1 p.2.2.2), p.2.2.1 - p.2.1)
def aux_prismCoordinates (n k : ℕ) (hkn : k ≤ n) :
    RealVector k × (ℝ × RealVector n) →
      (RealVector k × RealVector k) × RealVector (n - k + 1) := fun w =>
  let z := (aux_concatVectorEquiv n k hkn).symm w.2.2
  ((z.1, z.1 + w.1), aux_prismFiber w.2.1 z.1 z.2)
def aux_prismLpExponent (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin (n - k + 1)) : ℕ :=
  2 ^ ((prismIndex hk hkn i).1 + min (n - (prismIndex hk hkn i).1) 2)
def aux_topIndex (n : ℕ) (hn : 1 ≤ n) : Fin n := ⟨n - 1, by omega⟩
def aux_topFiberIndex (n : ℕ) : Fin (n - n + 1) := ⟨0, by omega⟩
def aux_topFiberVector (n : ℕ) (x : RealVector 1) : RealVector (n - n + 1) :=
  fun _ => x 0
def normalizedFunctionTuples (n : ℕ) : Set (Fin n → SchwartzMap (RealVector n) ℝ) :=
  {F | ∀ i, eLpNorm (F i) ((2 ^ (i.1 + min (n - i.1) 2) : ℕ) : ℝ≥0∞) volume = 1}
abbrev NormalizedFunctionTuple (n : ℕ) := {F : Fin n → SchwartzMap (RealVector n) ℝ //
  F ∈ normalizedFunctionTuples n}
def cubeBrascampLiebForm (n k : ℕ) (_hk : 1 ≤ k) (hkn : k ≤ n) (L : CubeKernel k)
    (F : RealVector n → ℝ) : ℝ :=
  ∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k),
    L (y.2 - y.1) *
      (∏ h : Fin k → Fin 2, F (concatVector n k hkn (cubeCorner y h) x)) ^
        (2 ^ min (n - k) 1)
def prismBrascampLiebForm (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (K : KKernel k)
    (F : Fin n → RealVector n → ℝ) : ℝ :=
  ∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k + 1),
    K (y.2 - y.1, coordinateSum y.1 + coordinateSum x) *
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn y x h i)
noncomputable def aux_singlyCancellativeShear (k : ℕ) :
    ((RealVector k × ℝ) × ℝ) ≃L[ℝ] ((RealVector k × ℝ) × ℝ) where
  toFun := fun uq => ((uq.1.1, uq.1.2 - uq.2), uq.2)
  invFun := fun uq => ((uq.1.1, uq.1.2 + uq.2), uq.2)
  left_inv := by
    rintro ⟨⟨u, t⟩, q⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact sub_add_cancel t q
    · rfl
  right_inv := by
    rintro ⟨⟨u, t⟩, q⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact add_sub_cancel_right t q
    · rfl
  map_add' := by
    rintro ⟨⟨u, t⟩, q⟩ ⟨⟨v, s⟩, r⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change t + s - (q + r) = (t - q) + (s - r)
        ring
    · rfl
  map_smul' := by
    rintro c ⟨⟨u, t⟩, q⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change c * t - c * q = c * (t - q)
        ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def singlyCancellativeKernel (k J : ℕ) (rho : Fin J → KKernel k)
    (phi : Fin J → ℝ → ℝ) : KKernel k :=
  fun u => ∑ j, ∫ q : ℝ, rho j (u.1, u.2 - q) * phi j q
def aux_singlyCancellativeExpandedKernel (k : ℕ) (rho : KKernel k)
    (phi : ℝ → ℝ) : ((RealVector k × ℝ) × ℝ) → ℝ := fun p =>
  rho (p.1.1, p.1.2 - p.2) * phi p.2
def aux_singlyCancellativeOriginalIntegrand (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ → ℝ := fun p =>
  rho (p.1.1.2 - p.1.1.1, coordinateSum p.1.1.1 + coordinateSum p.1.2 - p.2) *
    phi p.2 *
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn p.1.1 p.1.2 h i)
def aux_singlyCancellativeGlobalOriginalIntegrand (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    ((RealVector k × ℝ) × ℝ) × RealVector n → ℝ := fun p =>
  aux_singlyCancellativeExpandedKernel k rho phi p.1 *
    ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      F (prismIndex hk hkn i)
        (aux_prismPullback n k hkn h i p.1.1.1 p.1.1.2 p.2)
def aux_singlyCancellativeGlobalToOriginal (n k : ℕ) (hkn : k ≤ n) :
    ((RealVector k × ℝ) × ℝ) × RealVector n →
      ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ := fun p =>
  let q := (aux_fourBlockReorder k n).symm p
  (aux_prismCoordinates n k hkn q.1, q.2)
def aux_singlyCancellativeBaseChangeGeneral (n k : ℕ) :
    (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))) →
      ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ := fun p =>
  ((p.1, Fin.cons p.2.2.1 p.2.2.2), p.2.2.1 - p.2.1)
def aux_singlyCancellativeBaseIntegrand (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))) → ℝ := fun p =>
  rho (p.1.2 - p.1.1, coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2.2) *
    phi (p.2.2.1 - p.2.1) *
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn p.1 (Fin.cons p.2.2.1 p.2.2.2) h i)
def aux_singlyCancellativeAProduct (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (y : RealVector k × RealVector k) (r : ℝ) (x : RealVector (n - k)) : ℝ :=
  ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k),
    F (prismIndex hk hkn i.succ) (prismPoint hk hkn y (Fin.cons r x) h i.succ)
def aux_singlyCancellativeBProduct (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (y : RealVector k × RealVector k) (x : RealVector (n - k)) : ℝ :=
  ∏ h : Fin k → Fin 2,
    F (prismIndex hk hkn (0 : Fin (n - k + 1)))
      (concatVector n k hkn (cubeCorner y h) x)
abbrev aux_singlyCancellativeCSPairingSpace (n k : ℕ) :=
  (RealVector k × RealVector k) × (ℝ × RealVector (n - k))
def aux_singlyCancellativeCSFubiniReorder (n k : ℕ) :
    (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))) ≃ᵐ
      aux_singlyCancellativeCSPairingSpace n k × ℝ where
  toFun p := ((p.1, (p.2.1, p.2.2.2)), p.2.2.1)
  invFun q := (q.1.1, (q.1.2.1, (q.2, q.1.2.2)))
  left_inv := by rintro ⟨y, t, r, x⟩; rfl
  right_inv := by rintro ⟨⟨y, t, x⟩, r⟩; rfl
  measurable_toFun := by
    exact (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.snd)).prodMk
        measurable_snd.snd.fst
  measurable_invFun := by
    exact measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk
        (measurable_snd.prodMk measurable_fst.snd.snd))
def aux_singlyCancellativeCSRawR (n k : ℕ) (rho : KKernel k) :
    aux_singlyCancellativeCSPairingSpace n k → ℝ := fun p =>
  rho (p.1.2 - p.1.1, coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2)
def aux_singlyCancellativeCSRawA (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (phi : ℝ → ℝ) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeCSPairingSpace n k → ℝ := fun p =>
  ∫ r : ℝ, phi (r - p.2.1) *
    aux_singlyCancellativeAProduct n k hk hkn F p.1 r p.2.2
def aux_singlyCancellativeCSRawB (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeCSPairingSpace n k → ℝ := fun p =>
  aux_singlyCancellativeBProduct n k hk hkn F p.1 p.2.2
def aux_singlyCancellativeCSFubiniIntegrand (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : KKernel k) (phi : ℝ → ℝ) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeCSPairingSpace n k × ℝ → ℝ := fun p =>
  aux_singlyCancellativeCSRawR n k rho p.1 *
    (phi (p.2 - p.1.2.1) *
      aux_singlyCancellativeAProduct n k hk hkn F p.1.1 p.2 p.1.2.2) *
        aux_singlyCancellativeCSRawB n k hk hkn F p.1
def aux_singlyCancellativeSliceKernel (k : ℕ) (rho : KKernel k) : CubeKernel k :=
  fun u => ∫ q : ℝ, |rho (u, q)|
def aux_singlyCancellativeB2Integrand (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : KKernel k) (F : RealVector n → ℝ) :
    ((RealVector k × RealVector k) × RealVector (n - k)) × ℝ → ℝ := fun p =>
  let _hk := hk
  |rho (p.1.1.2 - p.1.1.1, coordinateSum p.1.1.1 + p.2 + coordinateSum p.1.2)| *
    (∏ h : Fin k → Fin 2,
      F (concatVector n k hkn (cubeCorner p.1.1 h) p.1.2)) ^ 2
def aux_singlyCancellativeB2OriginalIntegrand (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (rho : KKernel k) (F : RealVector n → ℝ) :
    (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) → ℝ := fun p =>
  let _hk := hk
  |rho (p.1.2 - p.1.1, coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2)| *
    (∏ h : Fin k → Fin 2,
      F (concatVector n k hkn (cubeCorner p.1 h) p.2.2)) ^ 2
noncomputable def aux_singlyCancellativeB2Reorder (k d : ℕ) :
    (RealVector k × RealVector k) × (ℝ × RealVector d) ≃ᵐ
      ((RealVector k × RealVector k) × RealVector d) × ℝ :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans
    MeasurableEquiv.prodAssoc.symm
noncomputable def aux_lastCoordinateSplit (k : ℕ) :
    RealVector (k + 1) ≃L[ℝ] (RealVector k × ℝ) where
  toFun x := (fun i => x i.castSucc, x (Fin.last k))
  invFun p := Fin.lastCases p.2 (fun i => p.1 i)
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    apply Prod.ext
    · funext i
      simp
    · simp
  map_add' x y := by
    apply Prod.ext
    · funext i
      simp
    · simp
  map_smul' c x := by
    apply Prod.ext
    · funext i
      simp
    · simp
  continuous_toFun := by
    exact (continuous_pi fun i => continuous_apply i.castSucc).prodMk
      (continuous_apply (Fin.last k))
  continuous_invFun := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using (continuous_snd : Continuous (fun p : RealVector k × ℝ => p.2))
    · have hcoord : Continuous (fun p : RealVector k × ℝ => p.1 j) :=
        (continuous_apply (A := fun _ : Fin k => ℝ) j).comp continuous_fst
      simpa only [Fin.lastCases_castSucc, Function.comp_apply] using hcoord
noncomputable def aux_singlyCancellativeLiftScalarShear (k : ℕ) :
    (((RealVector k × ℝ) × ℝ) × ℝ) ≃L[ℝ] (((RealVector k × ℝ) × ℝ) × ℝ) where
  toFun := fun p => (((p.1.1.1, p.1.2 - p.2), p.1.1.2 + p.2), p.2)
  invFun := fun p => (((p.1.1.1, p.1.2 - p.2), p.1.1.2 + p.2), p.2)
  left_inv := by
    rintro ⟨⟨⟨a, b⟩, t⟩, q⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · change (b + q) - q = b
          ring
      · change (t - q) + q = t
        ring
    · rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, t⟩, q⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · change (b + q) - q = b
          ring
      · change (t - q) + q = t
        ring
    · rfl
  map_add' := by
    rintro ⟨⟨⟨a, b⟩, t⟩, q⟩ ⟨⟨⟨a', b'⟩, t'⟩, q'⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · change t + t' - (q + q') = (t - q) + (t' - q')
          ring
      · change b + b' + (q + q') = (b + q) + (b' + q')
        ring
    · rfl
  map_smul' := by
    rintro c ⟨⟨⟨a, b⟩, t⟩, q⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · change c * t - c * q = c * (t - q)
          ring
      · change c * b + c * q = c * (b + q)
        ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def aux_singlyCancellativeLiftShear (k : ℕ) :
    ((RealVector (k + 1) × ℝ) × ℝ) ≃L[ℝ]
      (((RealVector k × ℝ) × ℝ) × ℝ) :=
  (((aux_lastCoordinateSplit k).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (aux_singlyCancellativeLiftScalarShear k)
abbrev aux_singlyCancellativeA2GroupedSource (k d : ℕ) :=
  (((RealVector k × ℝ) × (RealVector k × ℝ)) × RealVector (d + 1)) × ℝ
abbrev aux_singlyCancellativeA2Target (k d : ℕ) :=
  ((RealVector (k + 1) × RealVector (k + 1)) × ℝ) × RealVector (d + 1)
noncomputable def aux_singlyCancellativeA2CoordinatesGrouped (k d : ℕ) :
    aux_singlyCancellativeA2GroupedSource k d → aux_singlyCancellativeA2Target k d := fun p =>
  (((Fin.lastCases p.1.1.1.2 p.1.1.1.1,
      Fin.lastCases p.1.1.2.2 p.1.1.2.1),
    p.1.1.1.2 - p.2), p.1.2)
noncomputable def aux_singlyCancellativeA2GroupedScalarShearEquiv (k d : ℕ) :
    aux_singlyCancellativeA2GroupedSource k d ≃ᵐ aux_singlyCancellativeA2GroupedSource k d where
  toFun p := (p.1, p.1.1.1.2 - p.2)
  invFun p := (p.1, p.1.1.1.2 - p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · dsimp
      ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · dsimp
      ring
  measurable_toFun :=
    (continuous_fst.prodMk
      ((continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).sub
        continuous_snd)).measurable
  measurable_invFun :=
    (continuous_fst.prodMk
      ((continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).sub
        continuous_snd)).measurable
noncomputable def aux_singlyCancellativeA2GroupedReorder (k d : ℕ) :
    aux_singlyCancellativeA2GroupedSource k d ≃ᵐ
      (((RealVector k × ℝ) × (RealVector k × ℝ)) × ℝ) × RealVector (d + 1) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
noncomputable def aux_singlyCancellativeA2GroupedLastCoordinateMap (k d : ℕ) :
    (((RealVector k × ℝ) × (RealVector k × ℝ)) × ℝ) × RealVector (d + 1) →
      aux_singlyCancellativeA2Target k d := fun p =>
  ((((aux_lastCoordinateSplit k).symm p.1.1.1,
      (aux_lastCoordinateSplit k).symm p.1.1.2), p.1.2), p.2)
noncomputable def aux_singlyCancellativeA2GroupedLastCoordinateEquiv (k d : ℕ) :
    (((RealVector k × ℝ) × (RealVector k × ℝ)) × ℝ) × RealVector (d + 1) ≃ᵐ
      aux_singlyCancellativeA2Target k d := by
  let e := (aux_lastCoordinateSplit k).toHomeomorph.toMeasurableEquiv
  exact MeasurableEquiv.prodCongr
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.prodCongr e.symm e.symm) (MeasurableEquiv.refl ℝ))
    (MeasurableEquiv.refl (RealVector (d + 1)))
noncomputable def aux_singlyCancellativeA2CoordinatesGroupedEquiv (k d : ℕ) :
    aux_singlyCancellativeA2GroupedSource k d ≃ᵐ aux_singlyCancellativeA2Target k d :=
  (aux_singlyCancellativeA2GroupedScalarShearEquiv k d).trans
    ((aux_singlyCancellativeA2GroupedReorder k d).trans
      (aux_singlyCancellativeA2GroupedLastCoordinateEquiv k d))
noncomputable def aux_singlyCancellativeA2TargetCornerProduct (k d : ℕ)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (z : aux_singlyCancellativeA2Target k d) : ℝ :=
  ∏ h : Fin (k + 1) → Fin 2, ∏ i : Fin (d + 1),
    F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) (Fin.cast (by omega) i))
      (prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
        z.1.1 (aux_newPrismFiber k d z.2) h (Fin.cast (by omega) i))
noncomputable def aux_singlyCancellativeA2SourceCornerProduct (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (p : aux_singlyCancellativeA2GroupedSource k d) : ℝ :=
  (∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
    F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
      (prismPoint (n := k + 1 + d) (k := k) hk (by omega) (p.1.1.1.1, p.1.1.2.1)
        (Fin.cons p.1.1.1.2 (aux_oldPrismTail k d p.1.2)) h
        (Fin.cast (by omega) i.succ))) *
  (∏ h : Fin k → Fin 2, ∏ i : Fin (d + 1),
    F (prismIndex hk (by omega) (Fin.cast (by omega) i.succ))
      (prismPoint (n := k + 1 + d) (k := k) hk (by omega) (p.1.1.1.1, p.1.1.2.1)
        (Fin.cons p.1.1.2.2 (aux_oldPrismTail k d p.1.2)) h
        (Fin.cast (by omega) i.succ)))
def aux_singlyCancellativeA2TargetKernelFactor (k d : ℕ) (rho : KKernel k)
    (phi : ℝ → ℝ) (z : aux_singlyCancellativeA2Target k d) : ℝ :=
  |rho (fun i => (z.1.1.2 - z.1.1.1) i.castSucc,
    coordinateSum z.1.1.1 + coordinateSum z.2 - z.1.2)| *
      phi ((z.1.1.2 - z.1.1.1) (Fin.last k) + z.1.2) * phi z.1.2
def aux_singlyCancellativeA2SourceKernelFactor (k d : ℕ) (rho : KKernel k)
    (phi : ℝ → ℝ) (p : aux_singlyCancellativeA2GroupedSource k d) : ℝ :=
  |rho (p.1.1.2.1 - p.1.1.1.1,
    coordinateSum p.1.1.1.1 + p.2 + coordinateSum p.1.2)| *
      phi (p.1.1.1.2 - p.2) * phi (p.1.1.2.2 - p.2)
noncomputable def aux_singlyCancellativeWeightedAIntegrand (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (q : aux_singlyCancellativeCSPairingSpace n k × ℝ) : ℝ :=
  Real.sqrt |aux_singlyCancellativeCSRawR n k rho q.1| *
    (phi (q.2 - q.1.2.1) *
      aux_singlyCancellativeAProduct n k hk hkn F q.1.1 q.2 q.1.2.2)
noncomputable def aux_oldPrismTailEquiv (k d : ℕ) :
    RealVector (d + 1) ≃ᵐ RealVector (k + 1 + d - k) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1 + d - k) => ℝ)
    (finCongr (by omega))
noncomputable def aux_fourBlockTranspose
    (A B C D : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
      MeasurableEquiv.prodAssoc.symm).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl D))).trans
    (MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodAssoc.symm
      (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc))))
noncomputable def aux_outerSquareReorder
    (Y R X T : Type*) [MeasurableSpace Y] [MeasurableSpace R]
    [MeasurableSpace X] [MeasurableSpace T] :
    ((Y × R) × X) × T ≃ᵐ (Y × (T × X)) × R :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y)
      MeasurableEquiv.prodComm).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y)
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl R))).trans
    MeasurableEquiv.prodAssoc.symm)))
noncomputable def aux_singlyCancellativeA2SourceSquareReorder (k d : ℕ) :
    aux_singlyCancellativeA2GroupedSource k d ≃ᵐ
      aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × (ℝ × ℝ) :=
  let Y := RealVector k
  let X' := RealVector (k + 1 + d - k)
  let A := (Y × ℝ) × (Y × ℝ)
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A) (aux_oldPrismTailEquiv k d))
    (MeasurableEquiv.refl ℝ)).trans
  ((MeasurableEquiv.prodCongr
    (MeasurableEquiv.prodCongr (aux_fourBlockTranspose Y ℝ Y ℝ)
      (MeasurableEquiv.refl X')) (MeasurableEquiv.refl ℝ)).trans
    (aux_outerSquareReorder (Y × Y) (ℝ × ℝ) X' ℝ))
def singlyCancellativeLift (k J : ℕ) (rho : Fin J → KKernel k)
    (phi : Fin J → ℝ → ℝ) : KKernel (k + 1) :=
  fun u => ∑ j, ∫ q : ℝ,
    |rho j (fun i => u.1 i.castSucc, u.2 - q)| *
      phi j (u.1 (Fin.last k) + q) * phi j q
def aux_singlyCancellativeLiftExpandedKernel (k : ℕ) (rho : KKernel k)
    (phi : ℝ → ℝ) : ((RealVector (k + 1) × ℝ) × ℝ) → ℝ := fun p =>
  |rho (fun i => p.1.1 i.castSucc, p.1.2 - p.2)| *
    phi (p.1.1 (Fin.last k) + p.2) * phi p.2
noncomputable def aux_singlyCancellativeLiftA2_newPrismTailEquiv (k d : ℕ) :
    RealVector (d + 1) ≃ᵐ RealVector (k + 1 + d - (k + 1) + 1) := by
  let h : k + 1 + d - (k + 1) + 1 = d + 1 := by omega
  exact (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 1) => ℝ)
    (Fin.castOrderIso h).toEquiv).symm
noncomputable def aux_singlyCancellativeLiftA2_rawToTarget (k d : ℕ) :
    (((RealVector (k + 1) × ℝ) × ℝ) × RealVector (k + 1 + d)) →
      aux_singlyCancellativeA2Target k d := fun p =>
  let c := aux_prismCoordinates (k + 1 + d) (k + 1) (by omega)
    (p.1.1.1, (p.1.1.2, p.2))
  ((c.1, p.1.2), (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm c.2)
def doublyCancellativeKernel (n J : ℕ) (rho : Fin J → KKernel (n - 1))
    (phi : Fin J → ℝ → ℝ) : KKernel (n - 1) :=
  fun u => ∑ j, ∫ r : ℝ, ∫ s : ℝ,
    rho j (u.1, u.2 - r - s) * phi j r * phi j s
def aux_doublyCancellativeCSExpandedKernel (k : ℕ) (rho : KKernel k)
    (phi : ℝ → ℝ) : (((RealVector k × ℝ) × ℝ) × ℝ) → ℝ := fun p =>
  rho (p.1.1.1, p.1.1.2 - p.1.2 - p.2) * phi p.1.2 * phi p.2
abbrev aux_doublyCancellativeCSOriginalSpace (n k : ℕ) :=
  (((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ) × ℝ
def aux_doublyCancellativeCSOriginalIntegrand (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_doublyCancellativeCSOriginalSpace n k → ℝ := fun p =>
  rho (p.1.1.1.2 - p.1.1.1.1,
    coordinateSum p.1.1.1.1 + coordinateSum p.1.1.2 - p.1.2 - p.2) *
    phi p.1.2 * phi p.2 *
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn p.1.1.1 p.1.1.2 h i)
noncomputable def aux_doublyCancellativeCSGlobalReorder (n k : ℕ) :
    (((RealVector k × ℝ) × ℝ) × ℝ) × RealVector n ≃ᵐ
      (((RealVector k × ℝ) × ℝ) × RealVector n) × ℝ :=
  (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl ((RealVector k × ℝ) × ℝ)).prodCongr
      MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm
def aux_doublyCancellativeCSGlobalToOriginal (n k : ℕ) (hkn : k ≤ n) :
    (((RealVector k × ℝ) × ℝ) × ℝ) × RealVector n →
      aux_doublyCancellativeCSOriginalSpace n k := fun p =>
  (aux_singlyCancellativeGlobalToOriginal n k hkn (p.1.1, p.2), p.1.2)
def doublyCancellativeLift (n J : ℕ) (hn : 1 ≤ n) (rho : Fin J → KKernel (n - 1))
    (phi : Fin J → ℝ → ℝ) : KKernel n :=
  fun u => ∑ j, ∫ q : ℝ,
    |rho j (fun i => u.1 ⟨i.1, by omega⟩, u.2 - q)| *
      phi j (u.1 ⟨n - 1, by omega⟩ + q) * phi j q
noncomputable def aux_doublyCancellativeCSPairingScalarSwap (k : ℕ) :
    ((RealVector (k + 1) × RealVector (k + 1)) × (ℝ × RealVector 1)) →
      ((RealVector (k + 1) × RealVector (k + 1)) × (ℝ × RealVector 1)) :=
  fun p => (p.1,
    aux_prismTailSplitEquiv 1 (1 : Fin 2)
      ((aux_prismTailSplitEquiv 1 (0 : Fin 2)).symm p.2))
noncomputable def aux_doublyCancellativeCSRawB (k : ℕ) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) → ℝ := fun p =>
  ∫ s : ℝ, phi (s - coordinateSum p.2.2) *
    aux_singlyCancellativeBProduct (k + 1 + 1) (k + 1) (by omega) (by omega)
      F p.1 (fun _ => s)
noncomputable def aux_doublyCancellativeTailEquiv (k : ℕ) :
    RealVector (k + 1 + 1 - (k + 1)) ≃ᵐ RealVector 1 :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 1 => ℝ)
    (finCongr (Nat.add_sub_cancel_left (k + 1) 1))
noncomputable def aux_doublyCancellativePairEquiv (k : ℕ) :
    aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) ≃ᵐ
      ((RealVector (k + 1) × RealVector (k + 1)) × (ℝ × RealVector 1)) :=
  (MeasurableEquiv.refl (RealVector (k + 1) × RealVector (k + 1))).prodCongr
    ((MeasurableEquiv.refl ℝ).prodCongr (aux_doublyCancellativeTailEquiv k))
noncomputable def aux_doublyCancellativeCSPairingSwap (k : ℕ) :
    aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) →
      aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) := fun p =>
  (aux_doublyCancellativePairEquiv k).symm
    (aux_doublyCancellativeCSPairingScalarSwap k
      (aux_doublyCancellativePairEquiv k p))
noncomputable def aux_doublyCancellativeCSPairingScalarEquiv (k : ℕ) :
    ((RealVector (k + 1) × RealVector (k + 1)) × (ℝ × RealVector 1)) ≃ᵐ
      ((RealVector (k + 1) × RealVector (k + 1)) × (ℝ × RealVector 1)) :=
  (MeasurableEquiv.refl (RealVector (k + 1) × RealVector (k + 1))).prodCongr
    ((aux_prismTailSplitEquiv 1 (0 : Fin 2)).symm.trans
      (aux_prismTailSplitEquiv 1 (1 : Fin 2)))
noncomputable def aux_doublyCancellativeCSPairingSwapEquiv (k : ℕ) :
    aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) ≃ᵐ
      aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) :=
  (aux_doublyCancellativePairEquiv k).trans
    ((aux_doublyCancellativeCSPairingScalarEquiv k).trans
      (aux_doublyCancellativePairEquiv k).symm)
noncomputable def aux_doublyCancellativeRawPairingTailScalarEquiv (k : ℕ) :
    RealVector (k + 1 + 1 - (k + 1)) ≃ᵐ ℝ := by
  letI : Unique (Fin (k + 1 + 1 - (k + 1))) := by
    have hd : k + 1 + 1 - (k + 1) = 1 := by omega
    simpa only [hd] using (inferInstance : Unique (Fin 1))
  exact MeasurableEquiv.piUnique (fun _ : Fin (k + 1 + 1 - (k + 1)) => ℝ)
noncomputable def aux_doublyCancellativeRawPairingScalarShear :
    ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.1)
  invFun p := (p.2, p.2 - p.1)
  left_inv := by rintro ⟨x, q⟩; ext <;> ring
  right_inv := by rintro ⟨x, q⟩; ext <;> ring
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk (measurable_snd.sub measurable_fst)
noncomputable def aux_doublyCancellativeRawPairingTailShear (k : ℕ) :
    (RealVector (k + 1 + 1 - (k + 1)) × ℝ) ≃ᵐ
      (RealVector (k + 1 + 1 - (k + 1)) × ℝ) :=
  (aux_doublyCancellativeRawPairingTailScalarEquiv k).prodCongr
    (MeasurableEquiv.refl ℝ) |>.trans
      (aux_doublyCancellativeRawPairingScalarShear.trans
        ((aux_doublyCancellativeRawPairingTailScalarEquiv k).symm.prodCongr
          (MeasurableEquiv.refl ℝ)))
noncomputable def aux_doublyCancellativeRawPairingShear (k : ℕ) :
    aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ ≃ᵐ
      aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ := by
  let Y := RealVector (k + 1) × RealVector (k + 1)
  let X := RealVector (k + 1 + 1 - (k + 1))
  let inner : (ℝ × X) × ℝ ≃ᵐ (ℝ × X) × ℝ :=
    (MeasurableEquiv.prodAssoc : (ℝ × X) × ℝ ≃ᵐ ℝ × (X × ℝ)).trans
      (((MeasurableEquiv.refl ℝ).prodCongr
        (aux_doublyCancellativeRawPairingTailShear k)).trans
          (MeasurableEquiv.prodAssoc.symm :
            ℝ × (X × ℝ) ≃ᵐ (ℝ × X) × ℝ))
  exact
    ((MeasurableEquiv.prodAssoc :
      (Y × (ℝ × X)) × ℝ ≃ᵐ Y × ((ℝ × X) × ℝ)).trans
        (((MeasurableEquiv.refl Y).prodCongr inner).trans
          (MeasurableEquiv.prodAssoc.symm :
            Y × ((ℝ × X) × ℝ) ≃ᵐ (Y × (ℝ × X)) × ℝ)))
abbrev aux_doublyCancellativeCSRawBaseSpace (k : ℕ) :=
  (RealVector (k + 1) × RealVector (k + 1)) ×
    (ℝ × (ℝ × RealVector (k + 1 + 1 - (k + 1))))
def aux_doublyCancellativeCSRawBaseChange (k : ℕ) :
    aux_doublyCancellativeCSRawBaseSpace k × ℝ →
      aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1) := fun p =>
  (aux_singlyCancellativeBaseChangeGeneral (k + 1 + 1) (k + 1) p.1, p.2)
def aux_doublyCancellativeCSRawBaseIntegrand (k : ℕ) (rho : KKernel (k + 1))
    (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_doublyCancellativeCSRawBaseSpace k × ℝ → ℝ := fun p =>
  rho (p.1.1.2 - p.1.1.1,
    coordinateSum p.1.1.1 + p.1.2.1 + coordinateSum p.1.2.2.2 - p.2) *
      phi (p.1.2.2.1 - p.1.2.1) * phi p.2 *
        ∏ h : Fin (k + 1) → Fin 2,
          ∏ i : Fin ((k + 1 + 1) - (k + 1) + 1),
            F (prismIndex (by omega) (by omega) i)
              (prismPoint (by omega) (by omega) p.1.1
                (Fin.cons p.1.2.2.1 p.1.2.2.2) h i)
noncomputable def aux_doublyCancellativeCSRawFubiniReorder (k : ℕ) :
    aux_doublyCancellativeCSRawBaseSpace k × ℝ ≃ᵐ
      (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ where
  toFun p := (((p.1.1, (p.1.2.1, p.1.2.2.2)), p.2), p.1.2.2.1)
  invFun q := ((q.1.1.1, (q.1.1.2.1, (q.2, q.1.1.2.2))), q.1.2)
  left_inv := by rintro ⟨⟨y, ⟨t, ⟨r, x⟩⟩⟩, q⟩; rfl
  right_inv := by rintro ⟨⟨⟨y, ⟨t, x⟩⟩, q⟩, r⟩; rfl
  measurable_toFun := by
    change Measurable (fun p : aux_doublyCancellativeCSRawBaseSpace k × ℝ =>
      (((p.1.1, (p.1.2.1, p.1.2.2.2)), p.2), p.1.2.2.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q :
      (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ =>
      ((q.1.1.1, (q.1.1.2.1, (q.2, q.1.1.2.2))), q.1.2))
    fun_prop
def aux_doublyCancellativeCSRawFubiniIntegrand (k : ℕ) (rho : KKernel (k + 1))
    (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ → ℝ :=
  fun p =>
    rho (p.1.1.1.2 - p.1.1.1.1,
      coordinateSum p.1.1.1.1 + p.1.1.2.1 + coordinateSum p.1.1.2.2 - p.1.2) *
      (phi (p.2 - p.1.1.2.1) *
        aux_singlyCancellativeAProduct (k + 1 + 1) (k + 1) (by omega) (by omega)
          F p.1.1.1 p.2 p.1.1.2.2) *
        (phi p.1.2 *
          aux_singlyCancellativeBProduct (k + 1 + 1) (k + 1) (by omega) (by omega)
            F p.1.1.1 p.1.1.2.2)
def aux_doublyCancellativeCSRawSourceIntegrand (k : ℕ) (rho : KKernel (k + 1))
    (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ → ℝ := fun p =>
  rho (p.1.1.2 - p.1.1.1,
      coordinateSum p.1.1.1 + p.1.2.1 + coordinateSum p.1.2.2 - p.2) *
    phi p.2 *
    aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F p.1 *
    aux_singlyCancellativeCSRawB (k + 1 + 1) (k + 1) (by omega) (by omega) F p.1
def aux_doublyCancellativeCSRawTargetIntegrand (k : ℕ) (rho : KKernel (k + 1))
    (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ → ℝ := fun p =>
  aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p.1 *
    aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F p.1 *
      (phi (p.2 - coordinateSum p.1.2.2) *
        aux_singlyCancellativeBProduct (k + 1 + 1) (k + 1) (by omega) (by omega)
          F p.1.1 (fun _ => p.2))
noncomputable def aux_eraseCoordinateSplit (k : ℕ) (i : Fin (k + 1)) :
    RealVector (k + 1) ≃L[ℝ] (RealVector k × ℝ) where
  toFun x := (eraseVector i x, x i)
  invFun p := i.insertNth p.2 p.1
  left_inv x := by
    funext j
    refine i.succAboveCases ?_ (fun l => ?_) j
    · simp
    · simp [eraseVector]
  right_inv p := by
    apply Prod.ext
    · funext l
      simp [eraseVector]
    · simp
  map_add' x y := by
    apply Prod.ext
    · funext l
      simp [eraseVector]
    · simp
  map_smul' c x := by
    apply Prod.ext
    · funext l
      simp [eraseVector]
    · simp
  continuous_toFun := by
    exact (continuous_pi fun l => continuous_apply (i.succAbove l)).prodMk
      (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro j
    refine i.succAboveCases ?_ (fun l => ?_) j
    · simpa [Fin.succAboveCases] using
        (continuous_snd : Continuous (fun p : RealVector k × ℝ => p.2))
    · have hcoord : Continuous (fun p : RealVector k × ℝ => p.1 l) :=
        (continuous_apply (A := fun _ : Fin k => ℝ) l).comp continuous_fst
      simpa [Fin.succAboveCases, Function.comp_apply] using hcoord
noncomputable def aux_positivityKernelShear (k : ℕ) (i : Fin (k + 1)) :
    ((RealVector (k + 1) × ℝ) × ℝ) ≃L[ℝ]
      (((RealVector k × ℝ) × ℝ) × ℝ) :=
  (((aux_eraseCoordinateSplit k i).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (aux_singlyCancellativeLiftScalarShear k)
def positivityKernel (k : ℕ) (rho : KKernel k) (phi : ℝ → ℝ) (i : Fin (k + 1)) :
    KKernel (k + 1) :=
  fun u => ∫ q : ℝ,
    rho (eraseVector i u.1, u.2 - q) * phi (u.1 i + q) * phi q
def aux_positivityExpandedKernel (k : ℕ) (rho : KKernel k) (phi : ℝ → ℝ)
    (i : Fin (k + 1)) : ((RealVector (k + 1) × ℝ) × ℝ) → ℝ := fun p =>
  rho (eraseVector i p.1.1, p.1.2 - p.2) * phi (p.1.1 i + p.2) * phi p.2
noncomputable def aux_positivityIndexPerm (k : ℕ) (i : Fin (k + 1)) :
    Fin (k + 1) ≃ Fin (k + 1) :=
  (finSuccEquiv' i).trans (finSuccEquiv' (Fin.last k)).symm
noncomputable def aux_positivityCoordinatePerm (k : ℕ) (i : Fin (k + 1)) :
    RealVector (k + 1) ≃L[ℝ] RealVector (k + 1) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (k + 1) => ℝ)
    (aux_positivityIndexPerm k i)
noncomputable def aux_positivityFullIndexPerm (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) : Fin n ≃ Fin n :=
  let E := aux_concatIndexEquiv n (k + 1) hkn
  E.symm.trans ((Equiv.sumCongr (aux_positivityIndexPerm k i)
    (Equiv.refl (Fin (n - (k + 1))))).trans E)
noncomputable def aux_positivityFullCoordinatePerm (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) : RealVector n ≃L[ℝ] RealVector n :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => ℝ)
    (aux_positivityFullIndexPerm n k hkn i)
noncomputable def aux_positivityCubeEquiv (k : ℕ) (i : Fin (k + 1)) :
    (Fin (k + 1) → Fin 2) ≃ (Fin (k + 1) → Fin 2) :=
  Equiv.piCongrLeft (fun _ : Fin (k + 1) => Fin 2) (aux_positivityIndexPerm k i)
noncomputable def aux_positivityCoordinateMeasurableEquiv (k : ℕ) (i : Fin (k + 1)) :
    RealVector (k + 1) ≃ᵐ RealVector (k + 1) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ) (aux_positivityIndexPerm k i)
noncomputable def aux_positivityCubePairEquiv (k : ℕ) (i : Fin (k + 1)) :
    (RealVector (k + 1) × RealVector (k + 1)) ≃ᵐ
      (RealVector (k + 1) × RealVector (k + 1)) :=
  MeasurableEquiv.prodCongr (aux_positivityCoordinateMeasurableEquiv k i)
    (aux_positivityCoordinateMeasurableEquiv k i)
noncomputable def aux_positivityPrecomposeTuple (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Fin n → SchwartzMap (RealVector n) ℝ := fun a =>
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (aux_positivityFullCoordinatePerm n k hkn i).symm (F a)
def aux_positivityPrismRawIntegrand (n k : ℕ) (hkn : k + 1 ≤ n)
    (K : KKernel (k + 1)) (F : Fin n → RealVector n → ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) : ℝ :=
  K (y.2 - y.1, coordinateSum y.1 + coordinateSum x) *
    ∏ h : Fin (k + 1) → Fin 2, ∏ j : Fin (n - (k + 1) + 1),
      F (prismIndex (by omega) hkn j) (prismPoint (by omega) hkn y x h j)
def monotonicityKernel (k : ℕ) (rho : KKernel k) (phi : ℝ → ℝ) : KKernel (k + 1) :=
  positivityKernel k rho phi (Fin.last k)
end
end Auto


