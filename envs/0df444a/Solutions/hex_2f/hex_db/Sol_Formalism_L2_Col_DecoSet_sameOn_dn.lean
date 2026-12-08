-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.sameOn_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:34:45.91448+00:00
-- url     : https://prove2.me/submissions/a0a31d1a-8800-4485-9af4-65efc3ddde95

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution {B : Finset (HeightOneSpectrum (𝓞 E))} (d : DecoSet E n ST SG) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1)
    (hB : ∀ P' ∈ B, P' ≠ P.1 ∧ P' ≠ conjPrime₂ P.1) (f' : Sp E n → 𝓞 E ⧸ P.1.asIdeal) : DecoSet.SameOn B d (d.dn P f') := by
  intro P' hP'
  unfold DecoSet.dn
  split_ifs with hok
  · show localization₂ P'.asIdeal (d.1.dnN P) = localization₂ P'.asIdeal d.1.N
    exact ((d.2.dnN_spec P hne).2.2.1 P' (hB P' hP').1 (hB P' hP').2).localization_eq
  · rfl
end DecoSet
end Formalism.L2.Col
