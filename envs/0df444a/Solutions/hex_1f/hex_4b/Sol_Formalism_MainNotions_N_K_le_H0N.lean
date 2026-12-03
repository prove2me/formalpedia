-- Prove2me | solution 1 for Formalism.MainNotions.N.K.le_H0N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:11.366285+00:00
-- url     : https://prove2.me/submissions/6cc1098a-b615-4065-bcba-cc0af472389e

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_e9.hex_91.Thm_Formalism_MainNotions_N_K_plOf_mem_col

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
theorem _root_.solution {x : ℕ∞} {n : ℕ} (hn : n ∈ colsN i dc) {k : ℕ} (hk : k ∈ Finset.Ioo 0 D.R.t)
    (h : x ≤ invLen i (plOf i dc n) k) : x ≤ invariantsLengthSup i dc := by
  refine h.trans ?_
  unfold invariantsLengthSup
  have hm : (plOf i dc n, k) ∈ dc.col ×ˢ Finset.Ioo 0 D.R.t :=
    Finset.mem_product.2 ⟨plOf_mem_col i dc hn, hk⟩
  have h2 := Finset.le_sup (f := fun p : HeightOneSpectrum (𝓞 D.host.E) × ℕ => invLen i p.1 p.2) hm
  exact h2
end Formalism.MainNotions.N.K
