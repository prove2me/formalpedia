-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd.flag_fwd_kept
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:04:37.706247+00:00
-- url     : https://prove2.me/submissions/9312d825-006b-49de-9c94-7aecc1886ca8

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_d4.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionRegular
import Theorems.hex_68.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_val_lift_of
import Theorems.hex_61.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_exists_section
import Theorems.hex_a5.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_ratio_up
import Theorems.hex_7e.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_exists_coord
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_4f.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_comp_mem_mcPts
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_38.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_det_mem
import Theorems.hex_01.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_frame_gen
import Theorems.hex_eb.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_mCoordIdeal_le
import Theorems.hex_d6.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_map_mul_inv_map
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_ba.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_mem
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_regVal_eq
import Theorems.hex_d7.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_regVal_local
import Theorems.hex_98.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlagModel_isUnit_det_g
import Theorems.hex_92.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlagModel_x_chart_ne
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map
import Theorems.hex_9b.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_upV_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_e4.hex_c4.Thm_GlobalTheory_T_block_diag_valuation_normalization
import Theorems.hex_ab.hex_55.Thm_GlobalTheory_T_step_rows_inverse_nonzero_entry
import Theorems.hex_95.hex_26.Thm_GlobalTheory_T_valuation_ring_extension_specialization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
open GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
theorem _root_.solution (M : FlagModel y Ψ N j) (keep : Ψ × Fin N → Prop) {κ : Kk → K} {v : (Σ k, ιk k) → Σ k, ι k}
    (hb : IsBlockMap κ v)
    (hrange : ∀ k, k ∈ Set.range κ ↔ ((∀ p, M.blk p ≠ some k) ∨ ∃ p, keep p ∧ M.blk p = some k))
    {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {z : (Σ k, ιk k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal (y ∘ v))) (hG : M.GoodAt F (mCoordIdeal (pBase M v z))) :
    ∃ H : Ψ → Matrix (Fin N) (Fin N) ℂ, (∀ τ, IsBlockDiag j (H τ) ∧ (H τ).det ≠ 0) ∧
      ∀ p k, keep p → M.blk p = some k → ∃ α : ℂ, α ≠ 0 ∧ ∀ m : ι k,
        upV v z ⟨k, m⟩ = α * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) (pBase M v z) * minorIJ (H p.1) I (stepCols N j p.2) := by
  obtain ⟨κ', v', hb', hv'⟩ := exists_section M hb fun k h => (hrange k).2 (Or.inl h)
  let am := algebraMap M.Ω Φ
  have hx : (y ∘ v) ∘ v' = am ∘ M.x := funext fun q => by
    show y (v (v' q)) = am (M.x q)
    rw [hv']
    exact M.y_base q
  have hpb : pBase M v z = z ∘ v' := funext fun q => by
    show upV v z ⟨q.1.1, q.2⟩ = z (v' q)
    rw [← hv' q, upV_apply hb.2.1]
  rw [hpb] at hG ⊢
  have hzb : z ∘ v' ∈ mcPts (mCoordIdeal M.x) := comp_mem_mcPts hb' am hx hz
  let O := regRing (y ∘ v) z
  let val : O →+* ℂ := regVal hz
  obtain ⟨V, hOV, hpl⟩ := GlobalTheory.T.valuation_ring_extension_specialization Φ O val (regVal_local hz)
  have hO : ∀ {s}, RegAt M.x (mCoordIdeal (z ∘ v')) s → am s ∈ O := fun hs => ⟨_, val_lift_of am hb' hx hz hs⟩
  let Ag : Ψ → Matrix (Fin N) (Fin N) Φ := fun τ => (F.T τ)⁻¹.map am * M.g τ
  have hinvD : ∀ τ, ((F.T τ)⁻¹.map am).det ≠ 0 := fun τ => by
    have : ((F.T τ)⁻¹.map am).det = am ((F.T τ)⁻¹.det) := (RingHom.map_det am _).symm
    rw [this]
    refine (map_ne_zero am).2 fun h0 => ?_
    have h1 := Matrix.det_nonsing_inv_mul_det (F.T τ) (hF.1 τ).2.isUnit
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hAgB : ∀ τ, IsBlockDiag j (Ag τ) := fun τ =>
    (((hF.1 τ).1.inv (hF.1 τ).2.isUnit).map am).mul (M.g_block τ)
  have hAgD : ∀ τ, (Ag τ).det ≠ 0 := fun τ => by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hinvD τ) (M.isUnit_det_g τ).ne_zero
  choose b hbB hbT hbd hbV hbdet hbinv using fun τ => GlobalTheory.T.block_diag_valuation_normalization Φ V N j (Ag τ) (hAgB τ) (hAgD τ)
  let H : Ψ → Matrix (Fin N) (Fin N) Φ := fun τ => Ag τ * b τ
  have hHB : ∀ τ, IsBlockDiag j (H τ) := fun τ => (hAgB τ).mul (hbB τ)
  let wf : ∀ (p : Ψ × Fin N) (k : K), ι k → Φ := fun p k m =>
    ∑ I, am (F.u ⟨k, m⟩ I) * minorIJ (H p.1) I (stepCols N j p.2)
  have data : ∀ p, ∃ wc : Φ, wc ∈ V ∧ wc ≠ 0 ∧ wc⁻¹ ∈ V ∧ ∀ k, keep p → M.blk p = some k →
      ∃ c : ι k, upV v z ⟨k, c⟩ ≠ 0 ∧
        ∀ m, ∃ r, IsValueAt (y ∘ v) r z (upV v z ⟨k, m⟩ / upV v z ⟨k, c⟩) ∧ wf p k m = r * wc := by
    intro p
    by_cases hkp : keep p
    swap
    · exact ⟨1, V.one_mem, one_ne_zero, by simpa using V.one_mem, fun k h => absurd h hkp⟩
    cases hp : M.blk p with
    | none => exact ⟨1, V.one_mem, one_ne_zero, by simpa using V.one_mem, fun k _ hk => by cases hk⟩
    | some k =>
      obtain ⟨k₁, rfl⟩ := (hrange k).2 (Or.inr ⟨p, hkp, hp⟩)
      obtain ⟨c, hzc, hyc⟩ := exists_coord hb hz k₁
      have hdet : am (detFac j p.2 (F.T p.1)) ≠ 0 :=
        (map_ne_zero am).2 (detFac_ne_zero M.j_le p.2 (hF.1 p.1).1 (hF.1 p.1).2)
      have hE : am (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k') ≠ 0 := (map_ne_zero am).2 (Finset.prod_ne_zero_iff.2 fun k' _ =>
        zpow_ne_zero _ (M.x_chart_ne (mCoordIdeal_le hzb) hG k'))
      have hB : (∏ c ∈ stepCols N j p.2, b p.1 c c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => hbd p.1 c
      have rel : ∀ m, am (detFac j p.2 (F.T p.1)) * (∏ c ∈ stepCols N j p.2, b p.1 c c) * y ⟨κ k₁, m⟩ =
          am (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k') * wf p (κ k₁) m := fun m =>
        frame_gen M hF (RingHom.id Φ) hp m (hHB p.1) (hbB p.1) (hbT p.1) (by
          show (F.T p.1).map am * ((F.T p.1)⁻¹.map am * M.g p.1 * b p.1) = (M.g p.1).map (RingHom.id Φ) * b p.1
          rw [Matrix.mul_assoc ((F.T p.1)⁻¹.map am), map_mul_inv_map am (hF.1 p.1).2]
          rfl)
      obtain ⟨e, he, hw⟩ : ∃ e : Φ, e ≠ 0 ∧ ∀ m, wf p (κ k₁) m = e * y ⟨κ k₁, m⟩ :=
        ⟨am (detFac j p.2 (F.T p.1)) * (∏ c ∈ stepCols N j p.2, b p.1 c c) / am (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k'),
          div_ne_zero (mul_ne_zero hdet hB) hE, fun m => by
            rw [div_mul_eq_mul_div, rel m, mul_div_cancel_left₀ _ hE]⟩
      obtain ⟨m₀, hm₀, hm₀i⟩ := GlobalTheory.T.step_rows_inverse_nonzero_entry Φ V N j p.2 (H p.1) (ι (κ k₁)) (fun m I => am (F.u ⟨κ k₁, m⟩ I))
        (fun I m => am (F.u' I ⟨κ k₁, m⟩)) M.j_le (hHB p.1) (hbV p.1) (hbdet p.1) (hbinv p.1)
        (fun I m => hOV _ (hO (hG.2.1 _ I).2)) (fun m I => hOV _ (hO (hG.2.1 _ I).1)) (fun I I' hI hI' => by
          have := congrArg am (hF.2.2.1 p (κ k₁) hp I I' hI hI')
          rw [map_sum] at this
          simp only [map_mul] at this
          rw [this]
          split_ifs <;> simp)
      have hwc : wf p (κ k₁) c ≠ 0 := by rw [hw]; exact mul_ne_zero he hyc
      have hr : ∀ m, wf p (κ k₁) m = y ⟨κ k₁, m⟩ / y ⟨κ k₁, c⟩ * wf p (κ k₁) c := fun m => by
        rw [hw, hw]
        field_simp
      refine ⟨wf p (κ k₁) c, ?_, hwc, ?_, fun k' _ hk' => ?_⟩
      · exact sum_mem fun I _ => V.mul_mem _ _ (hOV _ (hO (hG.2.1 _ I).1)) (minorIJ_mem V.toSubring (hbV p.1) I _)
      · have h1 : y ⟨κ k₁, m₀⟩ / y ⟨κ k₁, c⟩ ∈ O := ⟨_, ratio_up hb hyc hzc⟩
        have h2 : (wf p (κ k₁) c)⁻¹ = y ⟨κ k₁, m₀⟩ / y ⟨κ k₁, c⟩ * (wf p (κ k₁) m₀)⁻¹ := by
          have hm₀' : wf p (κ k₁) m₀ ≠ 0 := hm₀
          rw [hr m₀] at hm₀' ⊢
          have h3 := left_ne_zero_of_mul hm₀'
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h3, one_mul]
        rw [h2]
        exact V.mul_mem _ _ (hOV _ h1) hm₀i
      · obtain rfl := Option.some.inj hk'
        exact ⟨c, hzc, fun m => ⟨_, ratio_up hb hyc hzc, hr m⟩⟩
  choose wc hwV hw0 hwinv hdat using data
  let T : Finset Φ := (Finset.univ.image fun t : Ψ × Fin N × Fin N => H t.1 t.2.1 t.2.2) ∪
    (Finset.univ.image fun τ => (H τ).det) ∪ (Finset.univ.image wc)
  have hT1 : ∀ τ a c, H τ a c ∈ T := fun τ a c => Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(τ, a, c), Finset.mem_univ _, rfl⟩))
  have hT2 : ∀ τ, (H τ).det ∈ T := fun τ => Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨τ, Finset.mem_univ _, rfl⟩))
  have hT3 : ∀ p, wc p ∈ T := fun p => Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩)
  have hTV : ∀ t ∈ T, t ∈ V := fun t ht => by
    rcases Finset.mem_union.1 ht with ht | ht
    · rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
        exact hbV _ _ _
      · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 ht
        exact det_mem V.toSubring (hbV τ)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ht
      exact hwV p
  obtain ⟨R, hOR, ψ, hTR, hψ, hinv⟩ := hpl T hTV
  let HR : Ψ → Matrix (Fin N) (Fin N) R := fun τ => Matrix.of fun a c => ⟨H τ a c, hTR _ (hT1 τ a c)⟩
  have hHR : ∀ τ, (HR τ).map R.subtype = H τ := fun τ => by ext a c; rfl
  refine ⟨fun τ => (HR τ).map ψ, fun τ => ⟨?_, ?_⟩, fun p k hkp hp => ?_⟩
  · intro a c hac
    have h0 : HR τ a c = 0 := Subtype.ext (hHB τ a c hac)
    show ψ (HR τ a c) = 0
    rw [h0, map_zero]
  · have e1 : R.subtype (HR τ).det = (H τ).det := by rw [RingHom.map_det]; exact congrArg _ (hHR τ)
    have e2 : (HR τ).det * ⟨(H τ).det⁻¹, hinv _ (hT2 τ) (hbdet τ) (hbinv τ)⟩ = 1 := Subtype.ext (by
      show R.subtype (HR τ).det * (H τ).det⁻¹ = 1
      rw [e1, mul_inv_cancel₀ (hbdet τ)])
    have e3 := congrArg ψ e2
    rw [map_mul, map_one, RingHom.map_det] at e3
    exact left_ne_zero_of_mul_eq_one e3
  · obtain ⟨c, hzc, hm⟩ := hdat p k hkp hp
    let wR : R := ⟨wc p, hTR _ (hT3 p)⟩
    have hβ : ψ wR ≠ 0 := by
      have e2 : wR * ⟨(wc p)⁻¹, hinv _ (hT3 p) (hw0 p) (hwinv p)⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (hw0 p))
      have e3 := congrArg ψ e2
      rw [map_mul, map_one] at e3
      exact left_ne_zero_of_mul_eq_one e3
    refine ⟨upV v z ⟨k, c⟩ / ψ wR, div_ne_zero hzc hβ, fun m => ?_⟩
    obtain ⟨r, hr, hw⟩ := hm m
    let uR : Finset (Fin N) → R := fun I => Subring.inclusion hOR ⟨am (F.u ⟨k, m⟩ I), hO (hG.2.1 _ I).1⟩
    let rR : R := Subring.inclusion hOR ⟨r, _, hr⟩
    have e1 : ∑ I, uR I * minorIJ (HR p.1) I (stepCols N j p.2) = rR * wR := Subtype.ext (by
      show R.subtype _ = r * wc p
      rw [map_sum]
      simp only [map_mul, ← minorIJ_map, hHR]
      exact hw)
    have e2 := congrArg ψ e1
    rw [map_sum] at e2
    simp only [map_mul, ← minorIJ_map] at e2
    have e3 : ∀ I, ψ (uR I) = valAt M.x (F.u ⟨k, m⟩ I) (z ∘ v') := fun I =>
      (hψ _).trans (regVal_eq hz _ (val_lift_of am hb' hx hz (hG.2.1 _ I).1))
    have e4 : ψ rR = upV v z ⟨k, m⟩ / upV v z ⟨k, c⟩ := (hψ _).trans (regVal_eq hz _ hr)
    simp only [e3] at e2
    rw [e4] at e2
    show upV v z ⟨k, m⟩ = _ * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) (z ∘ v') * minorIJ ((HR p.1).map ψ) I (stepCols N j p.2)
    rw [e2]
    field_simp
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
