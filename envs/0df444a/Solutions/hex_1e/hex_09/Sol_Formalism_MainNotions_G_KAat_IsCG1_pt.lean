-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.IsCG1.pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:51.100843+00:00
-- url     : https://prove2.me/submissions/feb06289-5dcf-4839-a64a-ca55d9688f61

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Theorems.hex_70.hex_58.Thm_Formalism_L2_G_ptOne_of
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p} {cl : Type}
variable {S : StepLevel F E σ J T f bad} {A : LocAt F E n G} {y : cl → UPts σ J (FiniteAdeleRing (𝓞 F) F)}
namespace Formalism.MainNotions.G.KAat
namespace IsCG1
theorem _root_.solution (H : OneHyp S A y) {i : G.comp} {L : G.P.Tup} {c : cl} {γ₀ : GL (Fin n) E} (h : IsCG1 S A y i L c γ₀)
    (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hx : A.IsPt i g x.1) :
    ∃ κ : S.U, x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * (y c).1 * κ.1 := by
  obtain ⟨g', κ₀, hL', hγ, hpt⟩ := h
  obtain ⟨κ, e1, -⟩ := ptOne_of S H.int H.hypP H.bad_p i L g' g
    ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (bc_mem hγ) (y c).2) (U_le κ₀.2)⟩ x hL' hL hpt hx
  refine ⟨κ₀ * κ, ?_⟩
  rw [e1]
  show _ * _ * _ * _ = _ * _ * (κ₀.1 * κ.1)
  group
end IsCG1
end Formalism.MainNotions.G.KAat
