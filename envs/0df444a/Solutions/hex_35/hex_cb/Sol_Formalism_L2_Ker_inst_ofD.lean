-- Prove2me | solution 1 for Formalism.L2.Ker.inst_ofD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:52:07.533636+00:00
-- url     : https://prove2.me/submissions/ceeeb781-5dbb-4838-972f-2027a3848af2

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_b3.hex_ae.Thm_Formalism_L2_Ker_inst_ambD
import Theorems.hex_76.hex_3e.Thm_Formalism_L2_Ker_coupling_index_set_finite
import Theorems.hex_3d.hex_7c.Thm_Formalism_L2_Ker_kerEquivC_of
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m)
  {D : D7} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (u : Pr.Word) (m2 : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution (hm : m2 + 1 < R.m) (hT : 0 < Pr.T u) (hTh : ThHypND W Ch sel mu cst G s B χ cD u m2)
    (b : L.β (m2 + 1)) (P : LevFam X.E X.K R.r Pr.vGs)
    (hK : KerHypOn W Ch sel mu cst L (ambOf s B χ cD) u m2 b (coupling_index_set_finite sel mu cst L u m2 b) P)
    (hlev : (cst.sharp = false ∧ P = rP0 Ch) ∨ (cst.sharp = true ∧ P = rPsymF Ch)) :
    ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst (ambOf s B χ cD) u m2) ∧
      (chKerC W Ch sel mu cst L (ambOf s B χ cD) u m2 b (coupling_index_set_finite sel mu cst L u m2 b) P
        (kerEquivC_of W Ch sel mu cst L (ambOf s B χ cD) u m2 b _ P hK)).Shape (chTh W Ch sel mu cst (ambOf s B χ cD) u m2) :=
  inst_ambD W Ch sel mu cst L (ambOf s B χ cD) u m2 hm hT hTh.2.1.1 hTh.2.2 b P hK hlev
end Formalism.L2.Ker
