-- Prove2me | solution 1 for Formalism.L2.Ker.locChr_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T04:47:04.028028+00:00
-- url     : https://prove2.me/submissions/cbe686f6-f790-406e-acaa-8a70c9797bb1

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_5f.hex_60.Thm_Formalism_L2_Ker_locChr_prod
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution (hS : QSep Pr sel mu) {n n' : ℕ} (Λ : LevFam X.E X.K n Pr.vGs) (Θ : LevQFam X.E X.K n (QE sel (mu : Chr X.F X.E X.K)))
    (Λ' : LevFam X.E X.K n' Pr.vGs) (Θ' : LevQFam X.E X.K n' (QE sel (mu : Chr X.F X.E X.K))) (g : FrmG Λ Θ) (g' : FrmG Λ' Θ') :
    (((Λ'.chr g'.2.1 * Θ'.chr g'.2.2) * (Λ.chr g.2.1 * Θ.chr g.2.2)⁻¹ : X.Kˣ) : X.K) =
      ∏ w : rowSG Pr sel mu, locChr sel mu Λ' Θ' g' w * (locChr sel mu Λ Θ g w)⁻¹ := by
  rw [Units.val_mul, Units.val_inv_eq_inv_val, locChr_prod sel mu hS, locChr_prod sel mu hS, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
end Formalism.L2.Ker
