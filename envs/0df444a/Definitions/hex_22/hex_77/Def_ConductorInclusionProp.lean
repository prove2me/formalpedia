-- Prove2me | Definitions.hex_22.hex_77.Def_ConductorInclusionProp
-- name    : ConductorInclusionProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:00:40.592638+00:00
-- url     : https://prove2.me/theorems/2277283c-2f0d-5279-9351-8d12045245c7
-- title:
--   Conductor subring carrier inclusion predicate
-- statement:
--   For two integer predicates $S_1, S_2 : \mathbb{Z} \to \mathrm{Prop}$ modeling quadratic conductor subring carriers, the inclusion relation is given by
--
--   $$\forall n \in \mathbb{Z},\; S_2(n) \implies S_1(n).$$
--
--   This predicate formalizes containment between conductor subrings in arithmetic geometry.

def ConductorInclusionProp (S1 S2 : Int -> Prop) : Prop := forall n : Int, S2 n -> S1 n


