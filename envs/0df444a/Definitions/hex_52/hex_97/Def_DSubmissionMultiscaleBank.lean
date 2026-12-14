-- Prove2me | Definitions.hex_52.hex_97.Def_DSubmissionMultiscaleBank
-- name    : DSubmissionMultiscaleBank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:32:16.271195+00:00
-- url     : https://prove2.me/theorems/529778b3-4a45-503a-9dfc-7e1a058cc208
-- title:
--   D module Submission.Multiscale.Bank
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscaleBoundaryOK
import Definitions.hex_97.hex_a4.Def_DSubmissionMultiscaleBoundaryValue2
import Definitions.hex_bd.hex_16.Def_DSubmissionMultiscaleFreeValue3
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_66.hex_83.Def_DSubmissionAdaptiveNativeLinearChargedMembersRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_e4.hex_f5.Def_DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The multiscale boundary table: the `Adjacent` contract and one normalized bank

Every adjacent grade pair of `boundaryPlans` computes the ranked physical rows
(`boundary_rows` + `free_value`, with the run facts from `boundary_ok`), so the
dispatched route satisfies `PackedMiddleSemantics.Adjacent`. The normalized
traversal of one bank is then OK with the overhead plus every boundary's bill. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular PortB)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open AdaptiveDFT.MiddleGradeTraversalRAM (up downBill upBill)
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-- Width-level facts. -/
structure WidthSetup (S : Shape) (B : S.Banks) (m f t : ℕ) : Prop where
  f_pos : 0 < f
  m_pos : 0 < m
  half : 2 * t = m + 1
  cover : ∀ v w : S.Label, Odd (S.diff v w).card → B.Covered v w

def msRoute : Handler (PortB .left) :=
  GradeBoundaryLinkRAM.route Multiscale.BoundaryRAM.execute h (S.boundaryPlans B m f t hL)

/-- The bill of one boundary: ordinary work, callbacks and the dispatch toll. -/
def boundaryBill (src dst : ℕ) (p : ℕ → ℕ) : ℕ :=
  boundaryWork B m f t src dst + price p (boundaryCallbacks B m f t src dst) + 22

def AdjacentContracts (p : ℕ → ℕ) (cap : ℕ) : Prop :=
  ∀ src dst, src ≤ t → dst ≤ t → (src + 1 = dst ∨ dst + 1 = src) →
    boundaryCap B m f t src dst ≤ cap ∧
    ∀ u ∈ boundaryCallbacks B m f t src dst, AtWidth h u (p u) cap

theorem ms_labelFacts : LabelFacts S :=
  ⟨S.labels_length, S.labelCode_lt, S.labelOf_labelCode, S.labelCode_labelOf⟩

theorem ms_planAt (src dst : ℕ) (hs : src ≤ t) (hd : dst ≤ t) :
    GradeBoundaryLinkRAM.planAt (S.boundaryPlans B m f t hL) src dst = S.boundaryPlan B m f t src dst hL := by
  unfold GradeBoundaryLinkRAM.planAt boundaryPlans
  rw [Tape.look_tab, if_pos (by omega), Tape.look_tab, if_pos (by omega)]

theorem ms_setup (hS : WidthSetup S B m f t) (src dst : ℕ) (hs : src ≤ t) (hd : dst ≤ t) :
    BoundarySetup S m f t src dst :=
  ⟨hS.f_pos, hS.m_pos, hS.half, by omega, by omega⟩

/-- One dispatched adjacent boundary: OK with its bill, the executor image, its shape
and the value-side facts. -/
theorem ms_edge (hS : WidthSetup S B m f t) (p : ℕ → ℕ) (cap : ℕ)
    (hc : AdjacentContracts B m f t h p cap) (src dst : ℕ) (hs : src ≤ t) (hd : dst ≤ t)
    (adj : src + 1 = dst ∨ dst + 1 = src) (X : Data)
    (hX : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (2 * (m + S.auxDim) * f)) X) :
    let b := msRoute B m f t hL h ((src, dst), X)
    b.OK (Multiscale.BoundaryRAM.image h (S.boundaryPlan B m f t src dst hL) X)
        (boundaryBill B m f t src dst p) cap ∧
      Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (2 * (m + S.auxDim) * f))
        (Multiscale.BoundaryRAM.image h (S.boundaryPlan B m f t src dst hL) X) ∧
      BoundaryFacts B m f t src dst hL h X p cap := by
  intro b
  obtain ⟨hcap, hcall⟩ := hc src dst hs hd adj
  obtain ⟨hok, hshape, hF⟩ := boundary_ok B m f t src dst hL h (ms_setup B m f t hS src dst hs hd)
    X hX p cap hcap hcall
  refine ⟨?_, hshape, hF⟩
  have eb : b = (Multiscale.BoundaryRAM.execute.run h
      (GradeBoundaryLinkRAM.planAt (S.boundaryPlans B m f t hL) src dst, X)).pay 22 0 :=
    GradeBoundaryLinkRAM.dispatch_bill _ _ _ _ _ _
  rw [eb, ms_planAt B m f t hL src dst hs hd]
  exact hok.pay (Nat.zero_le cap)

theorem le_list_sum (L : List ℕ) (a : ℕ) (ha : a ∈ L) : a ≤ L.sum :=
  List.le_sum_of_mem ha

theorem ms_adjacent (hS : WidthSetup S B m f t) (p : ℕ → ℕ) (cap : ℕ)
    (hc : AdjacentContracts B m f t h p cap) :
    PackedMiddleSemantics.Adjacent (msRoute B m f t hL h) t (2 ^ S.labelBits)
      (2 ^ (2 * (m + S.auxDim) * f)) (PackedWalshGauge.physicalQuery S.auxDim f hS.half) := by
  apply PackedMiddleSemantics.adjacent_from_ranked
  intro r hr src dst hsd X hX
  have hs : src ≤ t := by omega
  have hd : dst ≤ t := by omega
  have adj : src + 1 = dst ∨ dst + 1 = src := by omega
  obtain ⟨hok, hshape, hF⟩ := ms_edge B m f t hL h hS p cap hc src dst hs hd adj X hX
  dsimp only
  rw [hok.result]
  refine ⟨hshape, fun l hl i hi => ?_⟩
  have hU' : Rectangular (2 ^ S.labelBits) ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim)))) X := vol_comm S m f ▸ hX
  -- one price for every endpoint width of the keys
  let rp := ((S.keyList B).map fun σ => p (f * (2 * S.hsOf σ)) + p (f * (2 * S.hdOf σ))).sum
  have hrp : ∀ σ ∈ S.keyList B, p (f * (2 * S.hsOf σ)) ≤ rp ∧ p (f * (2 * S.hdOf σ)) ≤ rp := by
    intro σ hσ
    have := le_list_sum _ _ (List.mem_map_of_mem (f := fun σ => p (f * (2 * S.hsOf σ)) +
      p (f * (2 * S.hdOf σ))) hσ)
    exact ⟨le_trans (Nat.le_add_right _ _) this, le_trans (Nat.le_add_left _ _) this⟩
  have hfc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hsOf σ)) rp cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) rp cap := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := hF.frees σ hσ
    exact ⟨fun x => (h1 x).mono (hrp σ hσ).1 le_rfl, fun x => (h2 x).mono (hrp σ hσ).2 le_rfl⟩
  have hkcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose src + S.ell σ + 5 ≤ cap := by
    intro σ hσ
    obtain ⟨hcap, -⟩ := hc src dst hs hd adj
    have hmem := le_list_sum _ _ (List.mem_map_of_mem (f := fun σ => 2 ^ S.ell σ +
      3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ) hσ)
    refine le_trans ?_ hcap
    unfold boundaryCap
    dsimp only at hmem ⊢
    rw [Nat.mul_comm (2 ^ (f * (2 * (m + S.auxDim)))) (2 ^ S.ell σ)]
    generalize 2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim))) = Z at hmem ⊢
    generalize ((S.keyList B).map fun σ => 2 ^ S.ell σ +
      3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ).sum = K at hmem ⊢
    generalize (2:ℕ) ^ S.ell σ = E at hmem ⊢
    generalize (2:ℕ) ^ S.labelBits = A
    generalize (2:ℕ) ^ (f * (2 * (m + S.auxDim))) = V
    omega
  exact boundary_rows B m f t src dst hL h (ms_labelFacts (S := S)) hS.f_pos hS.half hS.m_pos X hX
    (free_value B m f t src dst hL h hS.f_pos hS.m_pos X hU' hS.cover (by omega) (by omega) _ cap
      hF.trees hF.freeRun rp hfc hkcap)
    hF.charged hF.freeShape hF.chargedRun _ cap hF.chargedWidth l hl i hi

theorem ms_bank_ok (hS : WidthSetup S B m f t) (p : ℕ → ℕ) (cap : ℕ)
    (hc : AdjacentContracts B m f t h p cap)
    (e : ℕ) (P : Tape ℕ) (G : Tape (ℕ × ℕ)) (U : Data)
    (hX : Rectangular (2 ^ S.labelBits) ((2 * t).choose t) (2 ^ (2 * (m + S.auxDim) * f))
      (MiddleGaugeReadoutRAM.image 0 1 P G U))
    (h1 : U.len + P.len + G.len + 2 ≤ cap) (ht : t + 2 ≤ cap) (he : t + e + 3 ≤ cap)
    (hcap : ∀ r < t, t + r + 2 ^ S.labelBits + (2 * t).choose (r + 1) +
      2 ^ (2 * (m + S.auxDim) * f) + 2 ≤ cap)
    (hy : 2 ^ S.labelBits + P.len + G.len + 2 ≤ cap) :
    let route := msRoute B m f t hL h
    let X := MiddleGaugeReadoutRAM.image 0 1 P G U
    let Y := up .left route t X t
    ((GradeBoundaryLinkRAM.normalized Multiscale.BoundaryRAM.execute).run h
        (S.boundaryPlans B m f t hL, ((t, e), P, G), U)).OK
      (MiddleGaugeReadoutRAM.image 1 ((2 : ℂ) ^ e / (t.factorial : ℂ) ^ 2) P G Y)
      (17 * GradeBoundaryLinkRAM.overhead t (2 ^ S.labelBits) (2 ^ (2 * (m + S.auxDim) * f)) e P G U Y +
        ∑ i ∈ range t, (boundaryBill B m f t (t - i) (t - i - 1) p + boundaryBill B m f t i (i + 1) p)) cap := by
  dsimp only
  unfold msRoute
  have edge (s d : ℕ) (hs : s ≤ t) (hd : d ≤ t) (adj : s + 1 = d ∨ d + 1 = s) (z : Data)
      (shape : Rectangular (2 ^ S.labelBits) ((2 * t).choose s) (2 ^ (2 * (m + S.auxDim) * f)) z) :
      let b := GradeBoundaryLinkRAM.route Multiscale.BoundaryRAM.execute h
        (S.boundaryPlans B m f t hL) ((s, d), z)
      b.OK b.val (boundaryBill B m f t s d p) cap ∧
        Rectangular (2 ^ S.labelBits) ((2 * t).choose d) (2 ^ (2 * (m + S.auxDim) * f)) b.val := by
    intro b
    obtain ⟨hok, hshape, -⟩ := ms_edge B m f t hL h hS p cap hc s d hs hd adj z shape
    have hok' : b.OK (Multiscale.BoundaryRAM.image h (S.boundaryPlan B m f t s d hL) z)
        (boundaryBill B m f t s d p) cap := hok
    refine ⟨⟨rfl, hok'.time, hok'.bound, hok'.valid⟩, ?_⟩
    rw [hok'.result]
    exact hshape
  have low (i : ℕ) (hi : i ≤ t) : Rectangular (2 ^ S.labelBits) ((2 * t).choose (t - i))
      (2 ^ (2 * (m + S.auxDim) * f))
      (MiddleGradeTraversalRAM.down .left (GradeBoundaryLinkRAM.route Multiscale.BoundaryRAM.execute h
        (S.boundaryPlans B m f t hL)) t (MiddleGaugeReadoutRAM.image 0 1 P G U) i) := by
    induction i with
    | zero => rw [MiddleGradeTraversalRAM.down.eq_1, Nat.sub_zero]; exact hX
    | succ i ih =>
      rw [MiddleGradeTraversalRAM.down.eq_2, show t - (i + 1) = t - i - 1 by omega]
      exact (edge (t - i) (t - i - 1) (by omega) (by omega) (Or.inr (by omega)) _ (ih (by omega))).2
  have high (i : ℕ) (hi : i ≤ t) : Rectangular (2 ^ S.labelBits) ((2 * t).choose i)
      (2 ^ (2 * (m + S.auxDim) * f))
      (up .left (GradeBoundaryLinkRAM.route Multiscale.BoundaryRAM.execute h
        (S.boundaryPlans B m f t hL)) t (MiddleGaugeReadoutRAM.image 0 1 P G U) i) := by
    induction i with
    | zero =>
      have := low t le_rfl
      rw [Nat.sub_self] at this
      rw [MiddleGradeTraversalRAM.up.eq_1]
      exact this
    | succ i ih =>
      rw [MiddleGradeTraversalRAM.up.eq_2]
      exact GradeBoundaryLinkRAM.add_shape _ _ _ _ _ _
        (edge i (i + 1) (by omega) hi (Or.inl rfl) _ (ih (by omega))).2
  have downOk (i : ℕ) (hi : i < t) :
      let b := downBill .left (GradeBoundaryLinkRAM.route Multiscale.BoundaryRAM.execute h
        (S.boundaryPlans B m f t hL)) t (MiddleGaugeReadoutRAM.image 0 1 P G U) i
      b.OK b.val (boundaryBill B m f t (t - i) (t - i - 1) p) cap := by
    unfold downBill
    exact (edge (t - i) (t - i - 1) (by omega) (by omega) (Or.inr (by omega)) _ (low i (by omega))).1
  have upOk (i : ℕ) (hi : i < t) :
      let b := upBill .left (GradeBoundaryLinkRAM.route Multiscale.BoundaryRAM.execute h
        (S.boundaryPlans B m f t hL)) t (MiddleGaugeReadoutRAM.image 0 1 P G U) i
      b.OK b.val (boundaryBill B m f t i (i + 1) p) cap ∧
        Rectangular (2 ^ S.labelBits) ((2 * t).choose (i + 1)) (2 ^ (2 * (m + S.auxDim) * f)) b.val := by
    unfold upBill
    exact edge i (i + 1) (by omega) (by omega) (Or.inl rfl) _ (high i (by omega))
  have hb := GradeBoundaryLinkRAM.normalized_ok Multiscale.BoundaryRAM.execute h
    (S.boundaryPlans B m f t hL) t e (2 ^ S.labelBits) (2 ^ (2 * (m + S.auxDim) * f)) cap P G U
    h1 ht he hcap
    (fun i hi => ⟨(downOk i hi).valid, (downOk i hi).bound⟩)
    (fun i hi => ⟨(upOk i hi).1.valid, (upOk i hi).1.bound, (upOk i hi).2⟩)
    (by rw [(high t le_rfl).1]; exact hy)
  dsimp only at hb
  refine hb.mono (Nat.add_le_add_left (Finset.sum_le_sum fun i hi => ?_) _) le_rfl
  exact Nat.add_le_add (downOk i (Finset.mem_range.mp hi)).time (upOk i (Finset.mem_range.mp hi)).1.time

end
end Multiscale.Shape


