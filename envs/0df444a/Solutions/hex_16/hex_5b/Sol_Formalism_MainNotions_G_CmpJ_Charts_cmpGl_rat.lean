-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.Charts.cmpGl_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:59:03.219573+00:00
-- url     : https://prove2.me/submissions/aad83667-4e12-44cf-b54a-43d85a3d3558

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a5.hex_04.Thm_Formalism_L2_G_Cmp_cmpC_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
attribute [instance] Charts.fin
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ} {G : GAtP p} {V : Type} [AddCommGroup V] [Module LL V]
open Formalism.MainNotions.G.CmpJ.Charts
variable (X : Charts σ J T f bad emb embLL G V) (e : LL →+* G.Kf) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
variable {X e pos}
namespace Formalism.MainNotions.G.CmpJ.Charts
theorem _root_.solution (x : V) : RatFn G e (X.cmpGl e pos x) := fun i L =>
  cmpC_rat (S := X.S (X.eC.symm i).1) (G := X.gat (X.eC.symm i).1) (e := e) (A := X.A (X.eC.symm i).1) (pos := pos)
    (embV := X.embV (X.eC.symm i).1) (yc := X.yc (X.eC.symm i).1) x (X.eC.symm i).2 L
end Formalism.MainNotions.G.CmpJ.Charts
