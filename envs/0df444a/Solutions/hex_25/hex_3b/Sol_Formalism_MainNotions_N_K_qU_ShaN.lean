-- Prove2me | solution 1 for Formalism.MainNotions.N.K.qU_ShaN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:42:48.770212+00:00
-- url     : https://prove2.me/submissions/0073cbe7-2388-4670-b984-79b663cc2769

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_6d.hex_c6.Thm_Formalism_MainNotions_N_K_qU_eO_mul
import Theorems.hex_90.hex_0a.Thm_Formalism_MainNotions_N_K_eON_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.K
theorem _root_.solution {k : ℕ} (hk : k ∈ Finset.Ioo 0 D.R.t)
    (hf : Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (k : ℤ) < ⊤) :
    qU (eON i).toNat (ShaN i k) = D.what₂.shaLen (D.nd.l i) k := by
  obtain ⟨e, he0, he⟩ := eON_eq i
  unfold ShaN
  rw [he, ENat.toNat_natCast, qU_eO_mul he0]
  obtain ⟨hk0, hkt⟩ := Finset.mem_Ioo.mp hk
  rw [D.nd.sha_eq (D.nd.l i) k hk0 hkt _ (ENat.natCast_toNat hf.ne).symm]
end Formalism.MainNotions.N.K
