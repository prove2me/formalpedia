-- Prove2me | Definitions.hex_36.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PFormGU
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PFormGU
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:36:10.647834+00:00
-- url     : https://prove2.me/theorems/36c57ad1-d85f-5db5-84c0-38f7b96539ef
-- title:
--   PForm GU
-- statement:
--   Definitions and structural lemmas for PForm GU, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PFormGU.lean

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal UpperTheory.Gal.CertificateRingHomMap
open GlobalTheory.LFun (KGL IsSatVecGL heckeVec satEig)
open GlobalTheory.CongL (SatU)
open GlobalTheory.LKDef.HeckeTraceForms (forms)
open scoped Classical
namespace UpperTheory.Gal.CertificateRingHomMap
structure HI {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (U : Submodule ℂ (UA E n → ℂ)) (S : Finset (Plc E)) where
  w : Plc E
  hw : IsSplitAt w
  h1 : w ∉ S
  h2 : cj w ∉ S
  B : Multiset ℂˣ
  hB : SatU U w B
  p : w.adicCompletion E
  hp : Formalism.UG.IsUnifV E w p
  i : ℕ
  hi : i ≤ n
end UpperTheory.Gal.CertificateRingHomMap


