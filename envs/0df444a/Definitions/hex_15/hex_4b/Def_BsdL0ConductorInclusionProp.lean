-- Prove2me | Definitions.hex_15.hex_4b.Def_BsdL0ConductorInclusionProp
-- name    : BsdL0ConductorInclusionProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:01:01.456372+00:00
-- url     : https://prove2.me/theorems/154b4a5a-d692-5fe0-8586-5e834b60a99a
-- title:
--   BSD L0 conductor subring inclusion relation
-- statement:
--   For two integer predicates $S_1, S_2 : \mathbb{Z} \to \mathrm{Prop}$ representing quadratic conductor subring carriers in BSD L0, inclusion is defined by
--
--   $$\forall n \in \mathbb{Z},\; S_2(n) \implies S_1(n).$$
--
--   This predicate captures conductor subring containment along ring class extensions.

def BsdL0ConductorInclusionProp (S1 S2 : Int -> Prop) : Prop := forall n : Int, S2 n -> S1 n


