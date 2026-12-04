-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.up_up_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:23.189837+00:00
-- url     : https://prove2.me/submissions/68fa2a0f-7806-4a11-9a5d-b8d2ecb240aa

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_01.hex_6e.Thm_Formalism_L2_Col_upN_upN_comm
import Theorems.hex_d4.hex_17.Thm_Formalism_L2_Col_Deco_up_f
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) {P P' : ST} (hP : MoveHyp ST SG P)
    (hP' : MoveHyp ST SG P') (hne : P ≠ P') (q q' : 𝓞 E) {x x' : Sp E n} (hx : x ∈ d.N) (hx' : x' ∈ d.N)
    (hx1 : x ∈ upN P'.1.asIdeal d.N x') (hx1' : x' ∈ upN P.1.asIdeal d.N x) :
    (d.up P q x).up P' q' x' = (d.up P' q' x').up P q x := by
  have hne1 : P.1 ≠ P'.1 := fun h => hne (Subtype.ext h)
  have hN : upN P'.1.asIdeal (upN P.1.asIdeal d.N x) x' = upN P.1.asIdeal (upN P'.1.asIdeal d.N x') x :=
    upN_upN_comm hd.lat hd.uni hP.ne hP'.ne hne1 (hP'.st P) (hP.st P') hx hx' hx1 hx1'
  obtain ⟨l1, u1, s1, -, -⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx
  obtain ⟨l1', u1', s1', -, -⟩ := upN_spec hd.lat hd.uni P'.1 hP'.ne hx'
  obtain ⟨-, -, s2, -, -⟩ := upN_spec l1 u1 P'.1 hP'.ne hx1'
  obtain ⟨-, -, s2', -, -⟩ := upN_spec l1' u1' P.1 hP.ne hx1
  ext1
  · exact hN
  · funext Q
    by_cases h1 : Q = P
    · subst h1
      rw [Deco.up_f_ne _ _ _ _ hne]
      funext y
      rw [Deco.up_f, Deco.up_f, Deco.up_f_ne _ _ _ _ hne]
      have e : localization₂ Q.1.asIdeal (upN Q.1.asIdeal (d.up P' q' x').N x) = localization₂ Q.1.asIdeal (upN Q.1.asIdeal d.N x) := by
        show localization₂ Q.1.asIdeal (upN Q.1.asIdeal (upN P'.1.asIdeal d.N x') x) = _
        rw [← hN]
        exact (s2 Q.1 hne1 (hP'.st Q)).localization_eq
      rw [e]
    · by_cases h2 : Q = P'
      · subst h2
        rw [Deco.up_f_ne _ _ _ _ h1]
        funext y
        rw [Deco.up_f, Deco.up_f, Deco.up_f_ne _ _ _ _ h1]
        have e : localization₂ Q.1.asIdeal (upN Q.1.asIdeal (d.up P q x).N x') = localization₂ Q.1.asIdeal (upN Q.1.asIdeal d.N x') := by
          show localization₂ Q.1.asIdeal (upN Q.1.asIdeal (upN P.1.asIdeal d.N x) x') = _
          rw [hN]
          exact (s2' Q.1 hne1.symm (hP.st Q)).localization_eq
        rw [e]
      · rw [Deco.up_f_ne _ _ _ _ h2, Deco.up_f_ne _ _ _ _ h1, Deco.up_f_ne _ _ _ _ h1, Deco.up_f_ne _ _ _ _ h2]
  · rfl
end Deco.Ok
end Formalism.L2.Col
