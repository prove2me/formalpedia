-- Prove2me | Definitions.hex_65.hex_9e.Def_AffBraidLang_ll
-- name    : AffBraidLang_ll
-- status  : Definition
-- author  : @LG
-- created : 2026-12-07T03:32:48.652987+00:00
-- url     : https://prove2.me/theorems/659e878b-c15c-5748-9c8e-65aff23c64c0
-- title:
--   The categorical Langlands setup attached to the affine braid group
-- statement:
--   The data structure on which the mission's local-to-global question is posed. `AffBraidLang.LanglandsCatSetup n AutK GalK`, for rings `AutK` (the automorphism side) and `GalK` (the Galois side), is the structure with three fields:
--
--   - `rhoAut : AffBraid n \to* MulAut AutK`, the action of the affine braid group on the automorphism side through multiplicative automorphisms;
--   - `rhoGal : AffBraid n \to* MulAut GalK`, the action on the Galois side;
--   - `param : GalK \to+* AutK`, the parameter map from the Galois side into the automorphism side.
--
--   The structure carries **no** well-formedness conditions: additivity of the actions (`IsRingAction`), nontriviality, injectivity and equivariance of `param`, and local intertwiners are all hypotheses of the goal theorem, not fields.
-- source:
--   The mission's own modeling of a categorical Langlands refinement at ring level; the braid actions and the parameter map are the algebraic shadow of a Hecke-category action and a Langlands parameter. L. Fargues and P. Scholze, "Geometrization of the local Langlands correspondence", arXiv:2102.13459 (2021), https://arxiv.org/abs/2102.13459. — the geometric (categorical) local Langlands correspondence whose refinements this models. D. Ben-Zvi, J. Francis and D. Nadler, "Integral transforms and Drinfeld centers in derived algebraic geometry", Journal of the American Mathematical Society 23 (2010), 909-953, https://arxiv.org/abs/0805.0157.

/-
Categorical Langlands setup attached to the affine braid group of type
`Ã_{n-1}`: two ring-valued representations of the affine braid group, a
parameter map between the target rings, and the nondegeneracy data needed for
the local-to-global categorical Langlands question.
-/
import Definitions.hex_0e.hex_e9.Def_AffBraidLang_hecke

namespace AffBraidLang

/-- A categorical Langlands setup attached to the affine braid group
`AffBraid n`: two rings `AutK` (automorphism side) and `GalK` (Galois side)
acted on by the affine braid group through ring automorphisms, together with a
parameter ring homomorphism `param : GalK →+* AutK`. The refinement question
is whether a local intertwining compatibility for every braid forces a global
intertwiner fixing the parameter map. -/
structure LanglandsCatSetup (n : ℕ) [NeZero n] (AutK GalK : Type)
    [Ring AutK] [Ring GalK] where
  /-- Action of the affine braid group on the automorphism side. -/
  rhoAut : AffBraid n →* MulAut AutK
  /-- Action of the affine braid group on the Galois side. -/
  rhoGal : AffBraid n →* MulAut GalK
  /-- Parameter map from the Galois side into the automorphism side (the
Langlands-parameter data the refinement is required to preserve). -/
  param : GalK →+* AutK

end AffBraidLang


