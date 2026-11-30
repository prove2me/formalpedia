-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.lift_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:56.956564+00:00
-- url     : https://prove2.me/submissions/c1dd22da-c2c6-4ff1-a0dd-5c4f32f7fcf9

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_1f.hex_4d.Thm_Formalism_MainNotions_N_K_Norm_conj_twistM
import Theorems.hex_5b.hex_33.Thm_Formalism_MainNotions_N_K_Norm_conjK
import Theorems.hex_8c.hex_7c.Thm_Formalism_MainNotions_N_K_Norm_conj_locC
import Theorems.hex_9c.hex_72.Thm_Formalism_MainNotions_N_K_Norm_isSubquotOfSums_of_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (dc : TruncatedSeriesCountingIdentities.Decl D i)
    (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (h : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc e') :
    TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i (rN i r ρ π) dc e' := by
  intro w hw hcol C hC V1 _ _ _ _ _ _ _ _ _ _ _ ρ1 L1 hc1 hs1 V2 _ _ _ _ _ _ _ _ _ _ _ ρ2 L2 hc2 hs2 F hF
  have hcx := fun x => conj_locC i C (conj_twistM _ (conjK i r ρ π hd x) ((chiU D.nd i 1)⁻¹))
  exact h w hw hcol C hC V1 ρ1 L1 hc1 (isSubquotOfSums_of_conj ρ1 _ _ hcx hs1)
    V2 ρ2 L2 hc2 (isSubquotOfSums_of_conj ρ2 _ _ hcx hs2) F hF
end Formalism.MainNotions.N.K.Norm
