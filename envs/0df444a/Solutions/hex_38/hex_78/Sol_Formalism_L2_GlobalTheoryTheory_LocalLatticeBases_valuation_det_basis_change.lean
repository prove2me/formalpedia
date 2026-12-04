-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.valuation_det_basis_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:43.714191+00:00
-- url     : https://prove2.me/submissions/d266426f-6b95-4b85-8d20-18e78889aafd

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Theorems.hex_6b.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_det_basis_change_mem_prime
import Theorems.hex_af.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_withTop_zero_le_add_neg
import Theorems.hex_1d.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_embT_eq
import Theorems.hex_67.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_val_nat_eq_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : FormsTied D u) (hU : UnramifiedAtLevelPrimes D u Tt.atT) (w : D.what₂.places.Pl) (hw : OverT D u w)
    (hs : (D.fm u).seenP w = true) (v : (D.mem u).A.vT)
    (i : ℕ) (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) (B B' : GL (Fin (D.R.N i)) D.host.E)
    (hB : IsLocBasis (D.mem u).A.T (Ld D u i hi c : Set _) B)
    (hB' : IsLocBasis (D.mem u).A.T (Lk Tt.atT i hi v c : Set _) B') :
    ((((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map
        (embT D ((D.fm u).tauOf w v))).det * (((D.mem u).A.T : ℂ))⁻¹ ∈ bwA_Ow D w := by
  obtain ⟨S, x, hS, hx0, hxe⟩ := det_basis_change_mem_prime D u Tt w hw v i hi c B B' hB hB'
  have hv := hU w hw hs v x hx0
  set σ := D.host.sigmaOf (D.eTau ((D.fm u).tauOf w v) : D.R.GG) with hσ
  set δ := (((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).det with hδ
  have hS0 : D.what₂.places.val w (S : D.what₂.LL) = 0 :=
    bwA_val_nat_eq_zero D.what₂.places w S (by rw [hw]; exact hS)
  have hvx : D.what₂.places.val w (D.embE (σ (x : D.host.E))) = D.what₂.places.val w (D.embE (σ δ)) := by
    rw [hxe, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, AddValuation.map_mul, AddValuation.map_pow,
      hS0, nsmul_zero, zero_add]
  rw [hvx] at hv
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine Subring.mem_map.2 ⟨D.embE (σ δ) * ((D.mem u).A.T : D.what₂.LL)⁻¹, ?_, ?_⟩
  · show (0 : WithTop ℤ) ≤ D.what₂.places.val w (D.embE (σ δ) * ((D.mem u).A.T : D.what₂.LL)⁻¹)
    rw [AddValuation.map_mul, AddValuation.map_inv, ← hw, D.what₂.places.val_resChar]
    exact withTop_zero_le_add_neg _ _ hv
  · rw [map_mul, map_inv₀, map_natCast, bwA_embT_eq]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
