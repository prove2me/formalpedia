-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.cv_epM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:02:04.295587+00:00
-- url     : https://prove2.me/submissions/4e10a676-8e54-47dd-98a4-a5b765be3ad0

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_87.hex_8a.Thm_Formalism_IndefR_CxPass_PassRep_cv_typeProj
import Theorems.hex_4a.hex_c1.Thm_Formalism_IndefR_CxPass_PassRep_rho_cv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.PassRep
theorem _root_.solution {s : ℕ} (H : I.Hyp s) (P : Subgroup G) (ψ : P →* Kˣ) (y : Fin I.Sg.D → K) :
    cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) ((I.epM P ψ).mulVec y) =
      ((I.A.fam.R I.A.fam.base.μ0).S.gaMat (I.A.fam.R I.A.fam.base.μ0).r (lvlIdem P ψ)).mulVec
        (cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) y) :=
  cv_typeProj (I.A.fam.R I.A.fam.base.μ0) I.A.fam.X (I.X.zs.Z I.A.fam.base.μ0) I.ρf (rho_cv I H) P ψ y
end Formalism.IndefR.CxPass.PassRep
